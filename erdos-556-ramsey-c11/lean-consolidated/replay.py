"""Build the RamseyC11 import graph with bounded local Lean concurrency."""

import argparse
import fcntl
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import os
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time


def available_memory_mib():
    try:
        if Path("/proc/meminfo").is_file():
            memory = Path("/proc/meminfo").read_text()
            return int(re.search(r"MemAvailable:\s+(\d+)", memory)[1]) // 1024
        pressure = subprocess.check_output(["/usr/bin/memory_pressure", "-Q"], text=True, timeout=1)
        total = int(re.search(r"The system has (\d+)", pressure)[1])
        free = int(re.search(r"System-wide memory free percentage:\s*(\d+)%", pressure)[1])
        return total * free // 100 // 2**20 if free >= 35 else 0
    except (OSError, TypeError, subprocess.SubprocessError):
        return None


class LeanMemoryLimit(RuntimeError):
    pass


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=range(1, 9), default=min(8, os.cpu_count() or 1),
                        help="upper limit on concurrent checks, adjusted to available memory")
    parser.add_argument("--build-dir", type=Path, help="cache directory (default: .lake/replay)")
    arguments = parser.parse_args()
    c11 = Path(__file__).resolve().parent
    c9 = c11.parents[1] / "erdos-556-ramsey-c9" / "lean"
    build = (arguments.build_dir or c11 / ".lake" / "replay").resolve()
    build.mkdir(parents=True, exist_ok=True)
    lease = (build / "replay.lock").open("a")
    try:
        fcntl.flock(lease, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        parser.error("Another replay is using this build directory.")
    version = subprocess.check_output(["lean", "--version"], cwd=c11).strip()
    expected = (c11 / "lean-toolchain").read_text().strip().removeprefix("leanprover/lean4:v")
    if not version.startswith(f"Lean (version {expected},".encode()):
        parser.error(f"Use the pinned Lean {expected} toolchain.")
    if (c11 / "lean-toolchain").read_bytes() != (c9 / "lean-toolchain").read_bytes():
        parser.error("The C9 and C11 Lean toolchains must match.")

    sources, graph = {}, {}
    modules = {"RamseyC11": c11, "RamseyC9": c9}

    def visit(module):
        if module in sources:
            return
        package = modules[module.split(".")[0]]
        relative = Path(*module.split(".")).with_suffix(".lean")
        data = (package / relative).read_bytes()
        sources[module] = package, relative, data
        imports = []
        for row in data.decode().splitlines():
            match = re.match(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(.*)", row)
            if match:
                imports.extend(dep for dep in match[1].split("--", 1)[0].split()
                               if dep.split(".")[0] in modules)
            elif re.match(r"^\s*(?:namespace|open|set_option|def|abbrev|theorem|structure|inductive)\b", row):
                break
        graph[module] = tuple(dict.fromkeys(imports))
        for dependency in graph[module]:
            visit(dependency)

    visit("RamseyC11")
    signatures = {}
    for module in TopologicalSorter(graph).static_order():
        data = sources[module][2]
        parts = (version, data, *(signatures[dep].encode() for dep in graph[module]))
        signatures[module] = sha256(b"\0".join(parts) + b"\0").hexdigest()

    env = {**os.environ, "LEAN_PATH": str(build)}
    memory_mib = 4096
    plan = json.loads((c11 / "replay-limits.json").read_text())
    planned_limits = plan["modules"]
    budget_mib = plan["budget_mib"]

    def compile_module(module, limit):
        package, relative, data = sources[module]
        target = (build / relative).with_suffix(".olean")
        stamp = target.with_suffix(".sha256")
        signature = signatures[module]
        if target.is_file() and stamp.is_file() and stamp.read_text().strip() == signature:
            return
        target.parent.mkdir(parents=True, exist_ok=True)
        if (package / relative).read_bytes() != data:
            raise RuntimeError(f"{relative} changed during replay. Restart the build.")
        print(f"Checking {module}", flush=True)
        with tempfile.TemporaryDirectory(dir=target.parent) as directory:
            output = Path(directory) / target.name
            result = subprocess.run(
                ["lean", "-j1", "-DElab.async=false", f"-M{limit}", "-o", str(output), str(relative)],
                cwd=package, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            if "excessive memory consumption detected" in result.stdout and limit < plan["maximum_module_mib"]:
                raise LeanMemoryLimit(module)
            if result.stdout:
                print(result.stdout, end="", flush=True)
            result.check_returncode()
            if (package / relative).read_bytes() != data:
                raise RuntimeError(f"{relative} changed during replay. Restart the build.")
            output.replace(target)
            for suffix in (".private", ".server"):
                extra = output.with_suffix(output.suffix + suffix)
                if extra.is_file():
                    extra.replace(target.with_suffix(target.suffix + suffix))
            stamp.write_text(signature + "\n")

    schedule = TopologicalSorter(graph)
    schedule.prepare()
    ready, running, limits = [], {}, {}
    idle_since = None
    with ThreadPoolExecutor(max_workers=arguments.jobs) as workers:
        while schedule.is_active():
            ready.extend(schedule.get_ready())
            # Cached objects need no worker reservation. Check their transitive
            # source signatures before asking the memory gate to admit Lean.
            for module in ready[:]:
                target = (build / sources[module][1]).with_suffix(".olean")
                stamp = target.with_suffix(".sha256")
                if target.is_file() and stamp.is_file() and stamp.read_text().strip() == signatures[module]:
                    ready.remove(module)
                    schedule.done(module)
            if not ready and not running:
                continue
            available = available_memory_mib() if ready else None
            capacity = budget_mib if available is None else min(budget_mib, max(0, available - plan["headroom_mib"]))
            ceiling = 1 if available is None else arguments.jobs
            reserved = sum(limit for _, limit in running.values())
            while ready and len(running) < ceiling:
                module = ready[-1]
                limit = limits.get(module, planned_limits.get(module, memory_mib))
                if reserved + limit > capacity:
                    break
                ready.pop()
                running[workers.submit(compile_module, module, limit)] = module, limit
                reserved += limit
            if not running:
                if idle_since is None:
                    idle_since = time.monotonic()
                    print("Waiting for memory pressure to ease.", flush=True)
                if time.monotonic() - idle_since >= 120:
                    raise RuntimeError("Insufficient available memory for the next Lean module. The largest consolidated reservation is 64 GiB, plus 8 GiB headroom; see README.md.")
                time.sleep(2)
                continue
            idle_since = None
            completed, _ = wait(running, timeout=2, return_when=FIRST_COMPLETED)
            for future in completed:
                module, limit = running.pop(future)
                try:
                    future.result()
                except LeanMemoryLimit:
                    limits[module] = min(plan["maximum_module_mib"], 2 * limit)
                    ready.append(module)
                else:
                    schedule.done(module)

    result = subprocess.check_output(
        ["lean", "-j1", f"-M{memory_mib}", "--stdin"], cwd=c11, env=env,
        input=b"import RamseyC11\n#check RamseyC11.ramseyNumber41\n#print axioms RamseyC11.ramseyNumber41\n",
    ).decode()
    match = re.search(r"'RamseyC11.ramseyNumber41' depends on axioms: \[([^\]]*)\]", result, re.S)
    if not match or set(map(str.strip, match[1].split(","))) != {"propext", "Classical.choice", "Quot.sound"}:
        raise RuntimeError(f"Unexpected final axiom inventory:\n{result}")
    print(result, end="")


if __name__ == "__main__":
    main()

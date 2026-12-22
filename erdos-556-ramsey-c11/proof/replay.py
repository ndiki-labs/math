"""Check package integrity and replay the selected reference certificates."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
from subprocess import PIPE, run
import sys
from time import monotonic


HERE = Path(__file__).resolve().parent


def check_hash(data, expected, label):
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"SHA-256 mismatch: {label}")


def check_file(record):
    path = HERE / record["path"]
    check_hash(path.read_bytes(), record["sha256"], record["path"])


def integrity(manifest):
    check_file(manifest["support"])
    for record in manifest["results"]:
        for item in (record["checker"], record["certificate"], *record["sources"]):
            check_file(item)
    print(f"Integrity verified for {len(manifest['results'])} certificate records.", flush=True)


def replay(records, directory):
    for record in records:
        start = monotonic()
        checker = directory / Path(record["checker"]["path"]).name
        output = run([sys.executable, "-B", str(checker)], cwd=directory,
                     stdout=PIPE, check=True).stdout
        reference = (HERE / record["certificate"]["path"]).read_bytes()
        if output != reference:
            raise ValueError(f"Output differs from the reference: {record['id']}")
        print(f"{record['id']}: {len(output):,} bytes matched ({monotonic() - start:.1f} s)",
              flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--integrity-only", action="store_true")
    mode.add_argument("--checks", nargs="+", metavar="ID")
    args = cli.parse_args()
    manifest = json.loads((HERE / "certificates.json").read_bytes())
    integrity(manifest)
    if args.integrity_only:
        return
    records = manifest["results"]
    if args.checks:
        unknown = set(args.checks) - {r["id"] for r in records}
        if unknown:
            cli.error(f"unknown check identifier(s): {', '.join(sorted(unknown))}")
        records = [r for r in records if r["id"] in args.checks]
    replay(records, HERE / "evidence")


if __name__ == "__main__":
    main()

# Erdős problem 556 · Verification from source

Christian Hissibini · NDIKI Labs · Lean 4.34.1 · Erdős problem 556

For \(n\ge4\), \(R_3(C_n)\le4n-3\). For odd \(n\ge5\), \(R_3(C_n)=4n-3\). See also the French instructions (`README.md`).

## Rebuild

Compare the archive’s SHA-256 digest with the digest obtained from its custodian. Extract it into an empty directory. Use a trusted POSIX environment with Python 3.11 or newer and Lean 4.34.1 installed. The program uses POSIX file locks. Choose local storage with room for the compiled modules and logs. The verifier needs no additional Python packages, precompiled proof files, working repository or network downloads. If you use Elan, install the release specified in `lean-toolchain` first.

From this directory, select an empty output directory outside the package.

```sh
python3 -B replay.py --jobs 4 --memory-mib 81920 --build-dir ../verification-556
```

Use `--lean` followed by the absolute path to the compiler if needed. The driver verifies the Lean release and revision, isolates imports, reads the dependency graph with Lean, rebuilds the modules, checks the types and axioms, replays both final modules against the new imports and inspects the dependencies of all four proofs. It checks the files again before reporting success.

Require a zero exit code and `SOURCE_PASSED`. Inspect the reported `run-…/result.json` for the four claims and checks. Consult the logs there and in `logs/` if a step fails. An earlier report, module count or parsed import graph alone cannot establish success.

## Claims

| Declaration | Statement |
| --- | --- |
| `Erdos556External.MasterScopeR180.master` | Every symmetric three-colouring on \(4n-3\) vertices contains a simple monochromatic cycle of length exactly \(n\), for \(n\ge4\). |
| `Erdos556External.MasterScopeR180.annexA` | The same for unordered edges represented by increasing pairs. |
| `Erdos556External.MasterScopeR180.least_order` | The least such order exists and is at most \(4n-3\). |
| `Erdos556External.OddEquality.odd_exact` | For odd \(n\ge5\), the property holds at \(4n-3\) and fails at every smaller order. |

Read the expanded types (`Verify556.lean`), definitions (`src/Erdos556/Statement.lean`), master (`src/MasterScopeR180.lean`), lower bound (`src/OddLower556.lean`) and corollary (`src/OddExact556.lean`). The type checks include lengths 5, 7, 9, 11, 13, 31, 33 and 583. The C9 and C11 proofs are included. Each of the four axiom lists must contain exactly `propext`, `Classical.choice` and `Quot.sound`.

To additionally replay the dependencies of **all four** declarations in one empty kernel environment, run the command below after the first command. Alternatively, start with `--full` and omit `--resume`.

```sh
python3 -B replay.py --jobs 4 --memory-mib 81920 --build-dir ../verification-556 --resume --full
```

Require `SOURCE_AND_FRESH_KERNEL_PASSED`. The final step may take many hours on a single core. It includes the odd corollary. Earlier separate checks of the master and corollary have a different scope.

## Resources and recovery

- Jobs count concurrent modules, subject to dependencies. Every Lean compilation uses `--trust=0 -j1`. The memory budget limits the sum of requested compilation limits. Allow additional room for the OS, mapped files and other work. Some C11 modules request limits of up to 65,536 MiB. Lower parallelism if needed. New starts slow down under memory pressure.
- To resume your own build, add `--resume` with the same output directory. The verifier checks the package and compiler identity, dependencies, outputs and logs, and counts reused results separately. Use a new directory for an independent verification or if you have incomplete, damaged or third-party build files.
- `python3 -B replay.py --integrity-only` checks files against the manifest. `python3 -B replay.py --check-imports --build-dir ../imports-556` also parses the headers with Lean. Both diagnostics stop before proof checking.
- Lean sources can run code, including tactics. Review the package and its provenance before execution. Check the archive digest independently of the internal manifest.

Dependency sources (`reference/README.md`) are included. Dependency licenses are in `licenses/`. Some source comments record earlier stages of development. `Verify556.lean` identifies the four statements to check.

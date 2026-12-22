# Consolidated Lean proof — 50 C₁₁ sources

This is the current consolidated organization of the C₁₁ formalization.
Its import graph contains 50 C₁₁ sources and 38 unchanged, shared C₉
dependencies.

With Python 3.10+ and the pinned Lean `v4.34.1` toolchain, from this directory:

```sh
python3 -B replay.py --jobs 1
```

The driver prints the theorem
`RamseyC11.ramseyNumber41 : RamseyC11.IsRamseyNumber 41` and requires the
axioms `propext`, `Classical.choice` and `Quot.sound`. It uses transitive
source signatures to reuse current cached objects. `--build-dir` selects
another cache; `--jobs` limits concurrent workers to 1–8. Each worker uses
one Lean thread. A lock prevents two drivers from writing the same cache.

A cold rebuild needs substantial memory: the largest accepted module used
about 53.15 GiB resident memory with a 64 GiB reservation. The driver uses
the validated [per-module plan](replay-limits.json), a 64 GiB total reservation
budget and 8 GiB available-memory margin. The largest reservation therefore
requires at least 72 GiB available at admission. Cached objects are adopted
before the memory gate; loading the final theorem still needs memory.

Objects are cached under `.lake/replay/` and are not committed. The largest
audited object was about 4.52 GiB and the accepted 88-object cache occupied
about 11.9 GiB. Allow additional disk space for temporary build outputs.
The standard Lake target is `RamseyC11`; the bounded replay driver is the
documented entry point for this layout.

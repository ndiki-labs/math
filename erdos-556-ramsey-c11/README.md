# The Three-Colour Ramsey Number of the 11-Cycle

Christian Hissibini · NDIKI Labs · Preprint, 1 December 2026, revised 22 December 2026

[Paper](MANUSCRIPT.pdf) · [Source](MANUSCRIPT.tex) · [French edition](fr/MANUSCRIT.pdf) · [Proof guide](proof/PROOF-GUIDE.md)

Keep the two extracted directories side by side. The archive includes the [C9 project](https://doi.org/10.5281/zenodo.25518912) to supply the 38 shared dependencies of the 50 consolidated C11 files. No download of the historical C11 layout is necessary.

## Verification

From this paper directory, use Python 3.10 or later and Lean 4.34.1 on Linux or macOS. Check the [memory and disk requirements](lean-consolidated/README.md) before starting. The largest module needs at least 72 GiB available for admission.

```sh
cd lean-consolidated
python3 -B replay.py --jobs 1
```

Expected result: `RamseyC11.ramseyNumber41 : RamseyC11.IsRamseyNumber 41`, with `propext`, `Classical.choice` and `Quot.sound`. The 33 independent numerical checks can be [replayed separately](proof/README.md) using Python and a C++20 compiler. From the paper directory, run

```sh
cd proof
python3 -B replay.py --integrity-only
python3 -B replay.py
```

Compile the two TeX sources separately with XeLaTeX or Tectonic in working copies. The manuscripts and data are licensed under CC BY 4.0 and the original code under MIT. See [LICENSE](LICENSE). Independent mathematical review remains pending.

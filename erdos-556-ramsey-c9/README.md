# The Three-Colour Ramsey Number of the 9-Cycle

Christian Hissibini · NDIKI Labs · Preprint, 29 November 2026, revised 22 December 2026

The English paper is [here](MANUSCRIPT.pdf) with its [source](MANUSCRIPT.tex). The [French edition](fr/MANUSCRIT.pdf) accompanies the same result. The [audit](AUDIT.md) maps the graph argument to the certificates. This preprint includes the complete Lean proof of both bounds. The [earlier software snapshot](https://doi.org/10.5281/zenodo.24605340) documents a preceding stage of the work.

## Verification

Install Lean 4.34.1 with Lake. From this directory, run

```sh
cd lean
lake build
lake env lean --stdin <<'EOF'
import RamseyC9
#check RamseyC9.ramseyNumber33
#print axioms RamseyC9.ramseyNumber33
EOF
```

The expected type is `RamseyC9.IsRamseyNumber 33`. The axiom list consists of `propext`, `Classical.choice` and `Quot.sound`. No external certificate is needed by Lean.

To check the 28 archived computations independently, return to the paper directory. The first command checks the archive and all 84 indexed files. The second executes all 28 programs using Python 3.10 or later and a C++20 compiler. Run only material you trust, with Python assertions enabled.

```sh
python3 -B replay.py --integrity-only
python3 -B replay.py --all
```

Compile the two TeX sources separately with XeLaTeX or Tectonic in working copies. The manuscripts and data are licensed under CC BY 4.0 and the original code under MIT. See [LICENSE](LICENSE). Independent mathematical review remains pending.

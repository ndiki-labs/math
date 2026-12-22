# Proof materials for the three-colour Ramsey number of the 11-cycle

Christian Hissibini, NDIKI Labs

These materials support the main argument for R_3(C_11) = 41. The
33 reference JSON outputs and their Python and C++ checkers are in
evidence/. The certificate index lists the file digests and the code
dependencies. The two dense-block lemmas, proof guide and audit
describe the mathematical reduction and how each check is used.
The Lean source bundle is supplied alongside these materials.
It verifies both bounds of $R_3(C_{11})=41$, with the required $C_9$
modules and the proof replay driver.

Use Python 3.10 or later and a C++20 compiler. Run the following
commands from the directory containing this README.

    python3 -B replay.py --integrity-only
    python3 -B replay.py --checks c11-block40-41-pivot c11-minimal-odd-girth5
    python3 -B replay.py

The last command replays all 33 checks. Every output is compared
byte for byte with its reference JSON. `SHA256SUMS` lists the
SHA-256 digests of the accompanying files.

- [Proof guide](PROOF-GUIDE.md)
- [Two dense-block lemmas](LEMMAS.md)
- [Audit](AUDIT.md)
- [Certificate index](certificates.json)

## Tooling provenance

Episteme carried out the proof exploration under the author's direction.
Episteme-R coordinated the candidate reductions and exact checks.
OpenAI Codex served as the natural-language interface for relaying the
author's instructions. External language models also supplied informal
feedback on intermediate strategies. Episteme-R assembled the formal
proof and received verdicts from Episteme’s Mathematical Formalizer.
The Lean kernel independently verifies the final theorem.

The checkers run with standard Python and a C++20 compiler. Run Python
with assertions enabled. All 33 outputs were reproduced byte for byte
from an isolated copy of the accompanying archive.

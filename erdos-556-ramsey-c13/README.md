# Proof Materials for the Three-Colour Ramsey Number of the 13-Cycle

Christian Hissibini · NDIKI Labs · 12 December 2026

[English note](MANUSCRIPT.pdf) · [French note](fr/MANUSCRIT.pdf) · [Licence](LICENSE)

This technical supplement documents the argument for R₃(C₁₃) = 49. Detailed written arguments are in French. Independent mathematical review is pending.

## Reading order

1. [Proof assembly](PREUVE.md): lower colouring, stability, blocks, odd girth, cliques and the terminal handoff.
2. [Coverage map and scientific references](AUDIT.md): the source freeze’s route through all graph cases. The map is not a new validation of the graph implications.
3. [Last two profiles](DERNIERS-PROFILS.md), [exact reference](certificat-exact.json) and [calculator](certificat.py).
4. [Long external paths](preuve/C13-PETITES-CLIQUES-OREILLES-LONGUES.md): p counts the edges of a path wholly outside the clique. The complete clique-to-clique ear has p+2 edges. The recorded final value p=11 therefore means a 13-edge ear.
5. [All selected written notes and programs](preuve/) and [source hashes and editorial changes](PROVENANCE.json).

## Reproduction

From a clean extraction, with Python 3.10 or later and its standard library:

```text
python3 -B verify.py --integrity-only
python3 -B verify.py
python3 -B verify.py --terminal-profiles
```

The default recalculates the witness counts, the block budgets and the numerical handoff through the six recorded terminal stages, then runs the selected block-order 36 and orders 37–39 programs. The last command additionally recomputes the two final profile calculations at order 49. References are compared as JSON values. The other selected programs are consultable but are not all rerun by these commands. No private receipt, transport decoder or Episteme service is needed. Python -O is refused because assertions are part of these controls.

These arithmetic checks do not prove that every possible graph reduces to their inputs. The written reductions require separate mathematical review. The supplement does not include a complete Lean proof.

## Attribution

The complete [English methodology statement](METHODOLOGY.md) and its [French translation](fr/METHODOLOGIE.md) describe the scope of the work.

## Bounded initial-reduction review

The [English review](review/INITIAL-REDUCTIONS.md) and [French companion](fr/REDUCTIONS-INITIALES.md) document the initial stability/block/path checks and their scope. Run `python3 -B review/check_initial_reductions.py` from this directory and compare its JSON value with [the retained reference](review/initial-reductions-reference.json). This command does not close the remaining graph reductions.

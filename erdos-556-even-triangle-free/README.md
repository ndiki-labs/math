# Even Cycles in Triangle-Free Graphs at Ramsey Density

Christian Hissibini — NDIKI Labs.

**Preprint — not peer reviewed. Version 1.0.0, prepared 12 December 2026.**

For every integer k ≥ 2, a finite simple triangle-free graph on 8k−3 vertices with at least ⌈binom(8k−3,2)/3⌉ edges contains a cycle on 2k distinct vertices. Chords are allowed.

| Edition | Manuscript | LaTeX |
| --- | --- | --- |
| English — primary | [PDF](MANUSCRIPT.pdf) | [Source](MANUSCRIPT.tex) |
| French — same scientific version | [PDF](fr/MANUSCRIT.pdf) | [Source](fr/MANUSCRIT.tex) |

## Reading and checking

Read the written proof in the manuscript. The [review and reproduction scope](AUDIT.md) explains what the accompanying exact program checks. From this directory, with Python 3.10 or later and its standard library, run:

```text
python3 -B verify.py
```

The command checks the file manifest, recomputes four rational polynomial identities and the three Bernstein rows, and compares the result with [the reference output](proof/expected-result.json). The [mathematical program](proof/check_algebra.py) is included. An integrity-only check is available with `python3 -B verify.py --integrity-only`. Run with assertions enabled.

To rebuild the PDFs, work in a separate copy to preserve the archived file hashes, using a TeX installation with the standard packages listed in each source. The delivered files were compiled with Tectonic 0.17.0:

```text
tectonic -X compile MANUSCRIPT.tex
cd fr
tectonic -X compile MANUSCRIT.tex
```

The [version notice](VERSION.json) and [citation](CITATION.md) apply to both languages. The [complete methodology statement](METHODOLOGY.md) has an [aligned French translation](fr/METHODOLOGIE.md).

## Licences

Copyright © 2026 Christian Hissibini. The English and French manuscripts and accompanying written material are licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The two Python verification programs are licensed under [MIT](LICENSES/MIT.txt). The [licence allocation](LICENSE.md) identifies the scope.

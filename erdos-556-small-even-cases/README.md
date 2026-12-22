# Small Even Cases for Three-Colour Cycle Ramsey Bounds

Christian Hissibini, NDIKI Labs. 12 December 2026.

This is a proof supplement for lengths 4,6,8,10, not a standalone research announcement.

| Cycle | Bound used | Target 4n−3 | Source |
| --- | ---: | ---: | --- |
| C4 | 11 | 13 | Radziszowski, DS1.18, Table XII |
| C6 | 12 | 21 | Same table |
| C8 | 16 | 29 | Same table |
| C10 | At most 27 | 37 | Afzaly–McKay, ex(27,C10)=111; counting argument below |

The [survey](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=61), revision 18 of 24 April 2026, uses ordinary edge-colouring Ramsey numbers and cycles as subgraphs, not induced cycles. Its three equal cycle parameters give the stated three-colour values. Restricting any complete graph of larger order to the required smaller order preserves the resulting monochromatic cycle, so all three values imply the stated upper bound.

For C10, the [Afzaly–McKay table](https://users.cecs.anu.edu.au/~bdm/data/extremal.html), section H={C10}, records 27 vertices, 111 edges and eight extremal graphs. Its legend marks lower bounds with ≥; the edge value 111 has no such mark. We use the exact upper bound as an external result. If a three-colouring of K27 avoided C10, each colour would have at most 111 edges. Their total would be at most 333, whereas K27 has 351 edges. This contradiction gives R3(C10)≤27≤37.

The external records, locations and checked date are in [SOURCES.json](SOURCES.json). Run `python3 -B check_arithmetic.py` from this directory and compare with [RESULT.json](RESULT.json). It checks the arithmetic conditional on the stated source values. It does not reprove the cited Ramsey values or the underlying extremal enumeration. No new peer review or Lean replay is claimed.

The manuscripts/documentation and mathematical records here are under CC BY 4.0; the Python program is under MIT. See [licences](LICENSE.md).

[Note](MANUSCRIPT.pdf) · [Source](MANUSCRIPT.tex) · [Français](fr/MANUSCRIT.pdf)

"""Rejoue les seuils entiers de C13-BLOCK36-THREE-COLOURS.md."""
import json
from math import comb
from pathlib import Path
from runpy import run_path


def certificate():
    prior = run_path(str(Path(__file__).with_name("verifier-c13-dense-block.py")))
    budget = prior["budget"]
    blue_max = 36 * 36 // 4 + budget(13, 49)
    colour_min = comb(49, 2) - 2 * blue_max
    assert (blue_max, colour_min) == (393, 390)

    rows = []
    for order in range(36, 40):
        size = order - 13
        opposite_min = 8 * (size - 20)
        endpoints = [6 * (size - 12), 10 * (size - 20),
                     8 * (size - 20), 7 * (size - 19)]
        assert min(endpoints) == opposite_min
        assert size - 11 <= 20 - 11 + 19 - 11 and size - 12 <= 20 - 12 + 19 - 12

        cut = order * order // 4
        outside = budget(49 - order, 49)
        forced_missing = opposite_min - 1
        upper = cut + outside - forced_missing
        assert upper < colour_min
        rows.append(dict(order=order, intersection=size, opposite_min=opposite_min,
                         cut=cut, forced_missing=forced_missing, outside=outside, upper=upper))

    assert [row["upper"] for row in rows] == [370, 378, 388, 388]
    lower_order_cap = prior["budget"](48, 35)
    nonbip36_cap = max(prior["kopylov"](36, 13), prior["brandt"](36)) + rows[0]["outside"]
    nonbip37_block_cap = max(prior["kopylov"](37, 13), prior["brandt"](37))
    nonbip37_other_blocks_min = colour_min - nonbip37_block_cap
    nonbip37_without_order12 = budget(12, 13, omit=(12,))
    assert (lower_order_cap, nonbip36_cap) == (378, 376)
    assert (nonbip37_other_blocks_min, nonbip37_without_order12) == (65, 59)
    return dict(blue_max=blue_max, colour_min=colour_min, bipartite_rows=rows,
                lower_order_cap=lower_order_cap, nonbip36_cap=nonbip36_cap,
                nonbip37_other_blocks_min=nonbip37_other_blocks_min,
                nonbip37_without_order12=nonbip37_without_order12)


if __name__ == "__main__":
    print(json.dumps(certificate(), ensure_ascii=False, sort_keys=True, indent=2))

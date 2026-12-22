"""Verify the edge budget for a K8 using the shortest long ear."""

import json
from math import comb
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
PRIOR = run_path(str(ROOT / 'verifier-c13-clique10-cycles.py'))
BUDGET, EDGE_CAP = PRIOR['BUDGET'], PRIOR['EDGE_CAP']


def extra_attachments(multiple):
    return min(6 * multiple, 4 * multiple + 8)


def check_order(order):
    exterior = order - 8
    short_cap = 28 + exterior + extra_attachments(exterior) + 5 * (exterior - 1) // 2
    long_cap = 0
    for outside in range(exterior - 11):
        for multiple in range(outside + 1):
            light = outside - multiple
            multiple_cap = min(3 * multiple // 2, comb(multiple, 2))
            for endpoints in range(3):
                max_bonus = light if endpoints < 2 else 0
                for bonus in range(max_bonus + 1):
                    remaining = light - bonus
                    cut_cap = min(multiple * remaining, 2 * remaining + max(0, multiple - 2))
                    inside = min(EDGE_CAP(outside),
                                 EDGE_CAP(light) + multiple_cap + cut_cap,
                                 EDGE_CAP(outside - bonus) + bonus * remaining)
                    cap = (41 + exterior + 2 * outside - 2 * endpoints
                           + extra_attachments(multiple + endpoints)
                           + min(outside, bonus + 2) + inside)
                    long_cap = max(long_cap, cap)

    required = BUDGET(order)
    ceiling = max(short_cap, long_cap)
    assert ceiling < required, (order, short_cap, long_cap, required)
    return dict(order=order, short_cap=short_cap, long_cap=long_cap, ceiling=ceiling,
                required=required, margin=required - ceiling)


if __name__ == '__main__':
    print(json.dumps(dict(authored_by='EPISTEME',
                          orders=[check_order(order) for order in range(38, 50)]), indent=2))

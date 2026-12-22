"""Verify the edge budget for a K9 in each of the twelve remaining block orders."""

import json
from math import comb
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
PRIOR = run_path(str(ROOT / 'verifier-c13-clique10-cycles.py'))
BUDGET, EDGE_CAP = PRIOR['BUDGET'], PRIOR['EDGE_CAP']


def extra_attachments(multiple):
    return min(7 * multiple, max(6 * multiple, 4 * multiple + 9))


def check_order(order):
    exterior = order - 9
    short_cap = max(36 + 3 * exterior - 2 + extra_attachments(exterior - 1),
                    36 + 2 * exterior + extra_attachments(exterior))
    long_cap = 0
    profiles = 0
    for outside in range(exterior - 11):
        for multiple in range(outside + 1):
            light = outside - multiple
            inside = min(EDGE_CAP(outside),
                         EDGE_CAP(light) + min(multiple, comb(multiple, 2))
                         + min(multiple * light, 2 * light + max(0, multiple - 2)))
            for endpoints in range(3):
                cap = (44 + exterior - 2 * endpoints + 2 * outside + inside
                       + extra_attachments(multiple + endpoints))
                long_cap = max(long_cap, cap)
                profiles += 1

    required = BUDGET(order)
    ceiling = max(short_cap, long_cap)
    assert ceiling < required, (order, short_cap, long_cap, required)
    return dict(order=order, short_cap=short_cap, long_cap=long_cap, ceiling=ceiling,
                required=required, margin=required - ceiling, profiles=profiles)


if __name__ == '__main__':
    print(json.dumps(dict(authored_by='EPISTEME',
                          orders=[check_order(order) for order in range(38, 50)]), indent=2))

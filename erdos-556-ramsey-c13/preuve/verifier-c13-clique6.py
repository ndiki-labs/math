"""Verify the cut and ear budgets for a K6 in the dense C13 block."""

import json
from math import comb
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
PRIOR = run_path(str(ROOT / 'verifier-c13-clique7.py'))
BUDGET, EDGE_CAP, EXTERIOR_CAP = (PRIOR[key] for key in ('BUDGET', 'EDGE_CAP', 'exterior_cap'))


def path_cap(order, block):
    copies, tail = divmod(order, block)
    return copies * comb(block, 2) + comb(tail, 2)


def light_cap(order):
    quotient, remainder = divmod(order, 6)
    turan = comb(order, 2) - 6 * comb(quotient, 2) - remainder * quotient
    return min(EDGE_CAP(order), turan)


def long_ear_budget(exterior, outside, multiple, endpoints):
    light = outside - multiple
    cut = min(multiple * light, 3 * outside, 2 * outside + max(0, light - 6))
    interior = min(EXTERIOR_CAP(outside, multiple, 0, 0),
                   light_cap(light) + path_cap(multiple, 6) + cut)
    first_attachments = (8, 7, 2)[endpoints]
    bonus = min(outside + 1, light + min(2, multiple) + 1, (9, 5, 3)[endpoints])
    return (25 + exterior + 4 * outside + first_attachments + 4 * (multiple + endpoints)
            + bonus + interior)


def check_order(order):
    exterior = order - 6
    required = BUDGET(order)
    short_cap = 15 + 5 * exterior + 7 * (exterior - 1) // 2
    assert short_cap < required
    long_cap = 0
    surviving = []
    for outside in range(exterior - 11):
        ear_length = exterior - outside - 1
        for multiple in range(outside + 1):
            for endpoints in range(3):
                cap = long_ear_budget(exterior, outside, multiple, endpoints)
                long_cap = max(long_cap, cap)
                if cap >= required:
                    surviving.append((ear_length, multiple, endpoints))
    return dict(order=order, required=required, short_cap=short_cap, long_cap=long_cap,
                surviving_profiles=len(surviving),
                surviving_ear_lengths=sorted({length for length, _, _ in surviving}))


if __name__ == '__main__':
    orders = [check_order(order) for order in range(38, 50)]
    closed = [row['order'] for row in orders if not row['surviving_profiles']]
    assert closed == list(range(38, 43))
    print(json.dumps(dict(authored_by='EPISTEME', closed=closed, orders=orders), indent=2))

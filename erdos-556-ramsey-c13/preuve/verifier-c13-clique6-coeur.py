"""Verify the residual K6 profiles using the core and the internal marked paths."""

from functools import cache
from pathlib import Path
from runpy import run_path

import json

PRIOR = run_path(str(Path(__file__).with_name('verifier-c13-clique6.py')))
BUDGET = PRIOR['BUDGET']
OLD_CAP = PRIOR['long_ear_budget']
path_cap = PRIOR['path_cap']
light_cap = PRIOR['light_cap']


def reserve_credit(size, edges, outside_light):
    connected_cap = max((2 * big - 2 + path_cap(size - big, 6)
                         for big in range(7, size + 1)), default=0)
    no_six = max(connected_cap, path_cap(size, 5))
    if size >= 6 and edges > no_six and edges - path_cap(size - 6, 6) >= 14:
        return max(0, 12 - outside_light)
    if edges > path_cap(size, 4):
        return 2 * max(0, 2 - outside_light)
    return 0


@cache
def coupled(order, marked):
    light = order - marked
    best = 0
    for edges in range(path_cap(marked, 6) + 1):
        cut = min(marked * light, 2 * order)
        if marked == 12 and edges >= 27:
            cut = min(cut, 2 * light)
        if marked == 13 and edges >= 30:
            cut = min(cut, 3 * light)
        if light == 2 and marked >= 6 and edges >= 2 * marked - 2:
            cut = min(cut, 2 * marked - 2)
        best = max(best, cut + edges)

    for components in range(1, min(marked, light) // 3 + 1):
        for core_light in range(3 * components, light + 1):
            for attached in range(marked - 2):
                residual = marked - 3 - attached
                incident = {0: 0, 1: 3}.get(attached, attached)
                for edges in range(path_cap(residual, 6) + 1):
                    credit = reserve_credit(residual, edges, light - core_light) if components == 1 else 0
                    cut = 2 * order + core_light - 6 * components - credit
                    best = max(best, min(marked * light, cut) + 3 + incident + edges)
    return best + light_cap(light)


def cap(exterior, outside, multiple, endpoints):
    light = outside - multiple
    first_attachments = (8, 7, 2)[endpoints]
    base = 25 + exterior + 4 * outside + first_attachments + 4 * (multiple + endpoints)
    bonus = min(outside + 1, light + min(2, multiple) + 1, (9, 5, 3)[endpoints])
    return min(OLD_CAP(exterior, outside, multiple, endpoints), base + bonus + coupled(outside, multiple))


def check_order(order):
    exterior = order - 6
    floor = BUDGET(order)
    profiles = [(cap(exterior, outside, multiple, endpoints), exterior - outside - 1)
                for outside in range(exterior - 11)
                for multiple in range(outside + 1)
                for endpoints in range(3)]
    surviving = [length for ceiling, length in profiles if ceiling >= floor]
    return dict(order=order, required=floor,
                long_cap=max(ceiling for ceiling, _ in profiles),
                surviving_profiles=len(surviving),
                surviving_ear_lengths=sorted(set(surviving)))


if __name__ == '__main__':
    orders = [check_order(order) for order in range(38, 50)]
    closed = [row['order'] for row in orders if not row['surviving_profiles']]
    assert closed == list(range(38, 44))
    assert max(max(row['surviving_ear_lengths'], default=0) for row in orders) == 15
    print(json.dumps(dict(authored_by='EPISTEME', closed=closed, orders=orders), indent=2))

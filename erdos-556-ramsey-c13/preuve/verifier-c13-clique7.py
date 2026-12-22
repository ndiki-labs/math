"""Check the edge budgets for a K7 in a C13-free 2-connected block."""

from functools import cache
import json
from math import comb
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
PRIOR = run_path(str(ROOT / 'verifier-c13-clique10-cycles.py'))
BUDGET, EDGE_CAP = PRIOR['BUDGET'], PRIOR['EDGE_CAP']


def cap_without_long_ear(exterior):
    outer_cap = 3 * (exterior - 1)
    few_large = 21 + 5 * exterior + 5 + outer_cap
    many_large = max(
        21 + 5 * exterior + high
        + min(outer_cap, exterior - high + EDGE_CAP(exterior - high))
        for high in range(6, exterior + 1)
    )
    return max(few_large, many_large)


def marked_side_cap(left, right, defects):
    """Bound the marked vertices on one side without a marked six-edge path."""
    if min(left, right) < 3:
        return left
    bad_left = defects // ((right - 3) // 2 + 1)
    if left < bad_left + 4:
        return left
    bad_right = defects // (left - bad_left - 3)
    if right <= bad_right + 1:
        return left
    return min(left, 1 + defects // (right - bad_right - 1))


@cache
def exterior_cap(order, marked, near, exceptions):
    if order < 13:
        return EDGE_CAP(order)
    nonbipartite_cap = max((order - 1) ** 2 // 4 + 1, 6 * (order - 1))
    for edges in range(EDGE_CAP(order), nonbipartite_cap, -1):
        for left in range(order // 2 + 1):
            right = order - left
            defects = left * right - edges
            if defects < 0:
                continue
            left_cap = marked_side_cap(left, right, defects)
            right_cap = marked_side_cap(right, left, defects)
            for left_marked in range(max(0, marked - right_cap), min(left_cap, marked) + 1):
                right_marked = marked - left_marked
                first = max(0, near - (right - right_marked))
                last = min(left - left_marked, near)
                for left_near in range(first, last + 1):
                    right_near = near - left_near
                    near_defects = max(0, left_near * right_near - min(2, near // 2))
                    cross_defects = max(
                        0, left_near * right_marked + right_near * left_marked
                        - exceptions * max(left_marked, right_marked)
                    )
                    if near_defects + cross_defects <= defects:
                        return edges
    return min(EDGE_CAP(order), nonbipartite_cap)


@cache
def cap_with_bipartite_core(marked, light, active):
    best = 4 * marked + 2 * active + EDGE_CAP(light)
    for components in range(1, min(marked, active) // 3 + 1):
        for core_light in range(3 * components, active + 1):
            remaining = light - core_light
            light_cap = min(EDGE_CAP(light), EDGE_CAP(remaining) + core_light * remaining)
            best = max(best, 4 * marked + 2 * active + core_light - 9 * components + light_cap)
    return best


def cap_with_long_ear(exterior, outside, marked, endpoints, near):
    light = outside - marked
    path_vertices = exterior - outside
    if endpoints == 0:
        exceptions = near if near <= 2 else 1
    else:
        exceptions = int(near == 1)
    active = light - (near - exceptions)
    cut_cap = min(marked * active, 2 * marked + 3 * active, 3 * (marked + active))
    inside = min(
        exterior_cap(outside, marked, near, exceptions),
        EDGE_CAP(light) + min(2 * marked, comb(marked, 2)) + cut_cap,
        cap_with_bipartite_core(marked, light, active),
        EDGE_CAP(outside - near) + near * (light - near) + exceptions * marked + min(near // 2, 2),
    )
    attached_triples = near + 8 - 2 * endpoints - 2 * (near > 0)
    bonus = min(outside, attached_triples) + min(2, outside)
    if endpoints == 1 and near >= 2:
        bonus = min(outside, attached_triples) + 1
    if endpoints == 1 and near == 0 and outside >= 2:
        bonus = max(min(outside, attached_triples) + 1,
                    min(outside, attached_triples - 2) + 2)
    path_attachments = 2 if endpoints == 2 else 6
    base = 28 + exterior + path_attachments + 2 * outside + 4 * (marked + endpoints)
    best = base + inside + bonus + min(marked + endpoints, 5)
    for outside_high in range(max(0, 6 - endpoints), marked + 1):
        outside_other = outside - outside_high
        inside_high = min(inside, outside_other + EDGE_CAP(outside_other))
        quadruple_bonus = min(2, outside_other)
        cross_high = (4 * outside_other + quadruple_bonus
                      + min(4 * outside_high, path_vertices) + outside_high)
        high_bonus = min(bonus, cross_high - 3 * outside)
        best = max(best, base + inside_high + high_bonus + outside_high + endpoints)
    return best


def check_order(order):
    exterior = order - 7
    short_cap = cap_without_long_ear(exterior)
    long_cap = max(
        cap_with_long_ear(exterior, outside, marked, endpoints, near)
        for outside in range(exterior - 11)
        for marked in range(outside + 1)
        for endpoints in range(3)
        for near in range(outside - marked + 1 if endpoints < 2 else 1)
    )
    required = BUDGET(order)
    ceiling = max(short_cap, long_cap)
    assert ceiling < required, (order, short_cap, long_cap, required)
    return dict(order=order, short_cap=short_cap, long_cap=long_cap, ceiling=ceiling,
                required=required, margin=required - ceiling)


if __name__ == '__main__':
    print(json.dumps(dict(authored_by='EPISTEME',
                          orders=[check_order(order) for order in range(38, 50)]), indent=2))

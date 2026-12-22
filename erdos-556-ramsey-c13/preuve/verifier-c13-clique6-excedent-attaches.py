"""Check the attachment excess on a fixed ear and preserve its marked components."""

from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
import json
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
RETURNS = run_path(str(ROOT / 'verifier-c13-clique6-retours-reste.py'))
COMPONENTS = RETURNS['COMPONENTS']


def segment(left, right):
    return ((1 << (abs(right - left) + 1)) - 1) << min(left, right)


def shorter_ear(length, first, second):
    for start, finish in ((first, second), (second, first)):
        for a, b in permutations(start, 2):
            used = segment(0, a)
            if used & (1 << b):
                continue
            for c, d in permutations(finish, 2):
                middle = segment(b, c)
                if (middle & used) or ((used | middle) & (1 << d)):
                    continue
                if (used | middle) & segment(d, length):
                    continue
                size = a + abs(b - c) + length - d + 4
                if 6 <= size < length:
                    return True
    return False


def check_two_supports(length):
    tips = (*range(4), *range(length - 3, length + 1))
    shapes = [choice for degree in (4, 5) for choice in combinations(tips, degree)
              if all(not 3 <= right - left <= length - 4 for left, right in combinations(choice, 2))]
    expected = tuple((shapes[i], shapes[j]) for i, j in ((0, 6), (1, 1), (1, 7), (4, 4), (7, 7), (8, 10)))
    compatible = tuple(pair for pair in combinations_with_replacement(shapes, 2)
                       if not shorter_ear(length, *pair))
    assert len(shapes) == 13 and compatible == expected
    return dict(length=length, compatible_pairs=compatible)


@cache
def component_budgets(marked, light, ceiling, shape, short_return):
    outside = marked + light
    result = {}
    light_limit = RETURNS['light_cap'](light)
    for rich, marked_cap in COMPONENTS['marked_caps'](marked):
        loose = outside - 6 * rich
        empty_cut = 2 * loose - (4 if loose >= 4 else 0)
        core_cut = 2 * loose + light - 6
        cut_cap = min(marked * light, max(empty_cut, core_cut))
        if not short_return and shape in (2, 3) and rich:
            continue
        if shape == 2 and not short_return:
            marked_cap = min(marked // 2, marked_cap)
            cut_cap = min(cut_cap, light)
        if shape == 3 and not short_return:
            marked_cap = 0
        for marked_edges in range(12 * rich, min(marked_cap, ceiling) + 1):
            if shape == 3 and short_return and not marked_edges:
                continue
            for cut in range(min(cut_cap, ceiling - marked_edges) + 1):
                four = max(6 * rich, RETURNS['four_edge_endpoints'](marked, light, marked_edges, cut))
                if shape == -1:
                    marked_credit = four + 12 * rich
                elif shape <= 1:
                    marked_credit = 3 * four
                else:
                    two = RETURNS['two_edge_endpoints'](marked, marked_edges, light, cut)
                    zero_length_credit = marked if shape == 4 else 0
                    four_credit = 3 * four + (marked - four if shape == 4 else 0)
                    marked_credit = max(zero_length_credit + min(2, shape - 1) * two, four_credit)
                for light_edges in range(min(light_limit, ceiling - marked_edges - cut) + 1):
                    gain = marked_credit + RETURNS['light_credit'](shape, marked, light, light_edges, cut)
                    total = marked_edges + light_edges + cut
                    result[total] = min(gain, result.get(total, gain))
    return result


def compare(order, length, multiple, endpoints):
    exterior = order - 6
    outside = exterior - length - 1
    light = outside - multiple
    first = (8, 7, 2)[endpoints]
    bonus = min(outside + 1, light + min(2, multiple) + 1, (9, 5, 3)[endpoints])
    original_incidence = 25 + exterior + 4 * outside + first + 4 * (multiple + endpoints) + bonus
    remainder = COMPONENTS['long_cap'](exterior, outside, multiple, endpoints) - original_incidence
    endpoint_credit = 4 if length == 11 and endpoints == 2 else 0
    base = 15 + length + first + 4 * (endpoints + outside + multiple) + 4 - endpoint_credit
    no_path_two = multiple // 2 + light + RETURNS['light_cap'](light)
    independent_cap = RETURNS['PRESCRIBED']['INDEPENDENT'](outside, multiple)
    scenarios = [
        (-1, 0, remainder, 0, False),
        (0, 1, remainder, 0, False),
        (1, 3, remainder, 0, False),
        (2, 4, min(remainder, no_path_two), 0, False),
        (3, 6, min(remainder, independent_cap), 0, False),
        (4, 8, remainder, multiple, True),
    ]
    if multiple >= 2:
        scenarios.extend(((2, 4, remainder, 2, True), (3, 6, remainder, 2, True)))
    ceilings = []
    for shape, chords, cap, credit, short_return in scenarios:
        for edges, gain in component_budgets(multiple, light, cap, shape, short_return).items():
            paths_gain = RETURNS['prescribed_credit'](outside, edges, multiple, credit, endpoints)
            ceilings.append(base + chords + edges - max(paths_gain, gain))
    return max(ceilings)


def check_order():
    previous = RETURNS['check_order'](49)
    rows = []
    for case in previous['cases']:
        for row in case['surviving']:
            ceiling = compare(49, case['length'], row['multiple'], row['endpoints'])
            rows.append(dict(multiple=row['multiple'], endpoints=row['endpoints'], ceiling=min(row['ceiling'], ceiling)))
    floor = previous['floor']
    return dict(order=49, floor=floor, cases=[dict(length=11, prior=len(rows),
        removed=[row for row in rows if row['ceiling'] < floor],
        surviving=[row for row in rows if row['ceiling'] >= floor])])


if __name__ == '__main__':
    support_checks = [check_two_supports(length) for length in (11, 12)]
    order = check_order()
    assert len(order['cases'][0]['surviving']) == 10
    print(json.dumps(dict(authored_by='EPISTEME', support_checks=support_checks, orders=[order]), indent=2))

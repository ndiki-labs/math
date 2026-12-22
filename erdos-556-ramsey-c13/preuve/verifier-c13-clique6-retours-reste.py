"""Check three edge budgets against paths in the remainder of a minimal ear."""

from functools import cache
import json
from math import comb
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
PRESCRIBED = run_path(str(ROOT / 'verifier-c13-clique6-reste-prescrit.py'))
COMPONENTS = PRESCRIBED['COMPONENTS']
light_cap = COMPONENTS['light_cap']


@cache
def prescribed_credit(order, edges, multiple, chord_credit, endpoints):
    choices = []
    for size in range(order, 5, -1):
        if edges <= 6 * (size - 1):
            return chord_credit
        defects = size ** 2 // 4 - edges
        if defects < 0:
            break
        for small in range(size // 2 + 1):
            large = size - small
            missing = small * large - edges
            if missing < 0:
                continue
            split_options = []
            for length_side in range(6, small + 1):
                defect_limit = (length_side - 2) // 2
                rejected = missing // (defect_limit + 1)
                if small - rejected < length_side:
                    continue
                good = size - 2 * missing // (defect_limit + 1)
                side = small - rejected
                multiple_active = good - 1 + max(chord_credit, 3 * (good - 1))
                single_active = side + max(chord_credit, (3 if endpoints == 2 else 1) * (good - 1))
                valid = [multiple_active] if multiple > 0 else []
                if multiple <= order - good:
                    valid.extend((chord_credit + good, single_active))
                split_options.append(min(valid))
            choices.append(max(split_options, default=chord_credit))
        if edges > (size - 1) ** 2 // 4 + 1:
            break
        edges -= (size + 1) // 3
    else:
        return chord_credit
    return min(choices, default=chord_credit)


@cache
def two_edge_endpoints(marked, edges, light, cut):
    lower = (cut + light - 1) // light if light and cut > light else 0
    return next(count for count in range(lower, marked + 1)
                if edges <= max(comb(count, 2), count) + (marked - count) // 2)


@cache
def light_credit(shape, marked, light, edges, cut):
    if not cut:
        return 0
    credit = (cut + marked - 1) // marked if shape == 4 else 0
    for degree in range(2, light):
        sizes = [count for count in range(degree + 1, light + 1)
                 if edges <= (degree - 1) * (light - count) + light_cap(count)]
        empty_cap = (degree - 1) * light - comb(degree, 2)
        if edges <= empty_cap or not sizes or cut <= marked * (light - min(sizes)):
            continue
        if shape == -1:
            credit = max(credit, degree - 2)
        elif shape <= 1:
            three_edge_loss = 1 if shape == 0 else 2
            credit = max(credit, three_edge_loss * (degree - 1), 3 * (degree - 2))
        else:
            credit = max(credit, 3 * (degree - 1), (shape - 1) * degree)
    return credit


@cache
def four_edge_endpoints(marked, light, edges, cut):
    for count in range(marked + 1):
        if count == 1:
            continue
        unmarked_for_path = marked - count
        if edges > COMPONENTS['path_cap'](unmarked_for_path, 4) + count * unmarked_for_path + comb(count, 2):
            continue
        residual_cut = max(0, cut - count * light)
        if unmarked_for_path:
            degree, tail = divmod(residual_cut, unmarked_for_path)
            if unmarked_for_path * comb(degree, 2) + degree * tail > 2 * comb(light, 2):
                continue
        return count
    raise AssertionError((marked, light, edges, cut))


@cache
def budgets(marked, light, ceiling, shape, short_return):
    outside = marked + light
    marked_cap = max(cap for _, cap in COMPONENTS['marked_caps'](marked))
    cut_cap = min(marked * light, max(2 * outside - 4, 2 * outside + light - 6))
    if shape == 2 and not short_return:
        marked_cap = marked // 2
        cut_cap = min(cut_cap, light)
    if shape == 3 and not short_return:
        marked_cap = 0
    result = {}
    light_limit = light_cap(light)
    for marked_edges in range(min(marked_cap, ceiling) + 1):
        if shape == 3 and short_return and not marked_edges:
            continue
        for cut in range(min(cut_cap, ceiling - marked_edges) + 1):
            four = four_edge_endpoints(marked, light, marked_edges, cut)
            if shape <= 1:
                marked_credit = (3 if shape >= 0 else 1) * four
            else:
                two = two_edge_endpoints(marked, marked_edges, light, cut)
                zero_length_credit = marked if shape == 4 else 0
                four_credit = 3 * four + (marked - four if shape == 4 else 0)
                marked_credit = max(zero_length_credit + min(2, shape - 1) * two, four_credit)
            for light_edges in range(min(light_limit, ceiling - marked_edges - cut) + 1):
                gain = marked_credit + light_credit(shape, marked, light, light_edges, cut)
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
    base = 15 + length + first + 4 * (endpoints + outside + multiple) + 9 - endpoint_credit
    no_path_two = multiple // 2 + light + light_cap(light)
    independent_cap = PRESCRIBED['INDEPENDENT'](outside, multiple)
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
        for edges, gain in budgets(multiple, light, cap, shape, short_return).items():
            paths_gain = prescribed_credit(outside, edges, multiple, credit, endpoints)
            ceilings.append(base + chords + edges - max(paths_gain, gain))
    return max(ceilings)


def check_order(order):
    previous = PRESCRIBED['check_order'](order)
    cases = []
    for case in previous['cases']:
        rows = []
        for row in case['surviving']:
            ceiling = min(row['ceiling'], compare(order, case['length'], row['multiple'], row['endpoints']))
            rows.append(dict(multiple=row['multiple'], endpoints=row['endpoints'], ceiling=ceiling))
        cases.append(dict(length=case['length'], prior=len(rows),
                          removed=[row for row in rows if row['ceiling'] < previous['floor']],
                          surviving=[row for row in rows if row['ceiling'] >= previous['floor']]))
    return dict(order=order, floor=previous['floor'], cases=cases)


if __name__ == '__main__':
    orders = [check_order(order) for order in (48, 49)]
    assert [[len(case['surviving']) for case in row['cases']] for row in orders] == [[0], [29, 0]]
    print(json.dumps(dict(authored_by='EPISTEME', orders=orders), indent=2))

"""Couple the two ear cuts to prescribed paths in a dense exterior."""

from functools import cache
import json
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
PREVIOUS = run_path(str(ROOT / 'verifier-c13-clique6-coeur-sans-attaches.py'))
COMPONENTS = PREVIOUS['COMPONENTS']
INDEPENDENT = PREVIOUS['PREVIOUS']['independent_cap']


@cache
def credit(order, edges, multiple, chord_credit):
    choices = []
    for size in range(order, 5, -1):
        if edges <= 6 * (size - 1):
            return chord_credit
        defects = size ** 2 // 4 - edges
        if defects < 0:
            break
        small = next(a for a in range(size // 2 + 1) if a * (size - a) >= edges)
        good_side = small - defects // 3
        if good_side < 6:
            return chord_credit
        good = size - 2 * defects // 3
        active = max(chord_credit, good - 1) + good_side
        choices.append(active if multiple > order - good else min(active, chord_credit + good))
        if edges > (size - 1) ** 2 // 4 + 1:
            break
        edges -= (size + 1) // 3
    else:
        return chord_credit
    return min(choices, default=chord_credit)


def coupled_cap(exterior, length, multiple, endpoints):
    outside = exterior - length - 1
    light = outside - multiple
    first = (8, 7, 2)[endpoints]
    bonus = min(outside + 1, light + min(2, multiple) + 1, (9, 5, 3)[endpoints])
    original_incidence = 25 + exterior + 4 * outside + first + 4 * (multiple + endpoints) + bonus
    remainder = COMPONENTS['long_cap'](exterior, outside, multiple, endpoints) - original_incidence
    endpoint_credit = 4 if length == 11 and endpoints == 2 else 0
    base = 15 + length + first + 4 * endpoints + 4 * outside + 4 * multiple + 9 - endpoint_credit
    no_path_two = multiple // 2 + light + COMPONENTS['light_cap'](light)
    scenarios = [
        (3, remainder, 0),
        (4, min(remainder, no_path_two), 0),
        (6, min(remainder, INDEPENDENT(outside, multiple)), 0),
        (8, remainder, multiple),
    ]
    if multiple >= 2:
        scenarios.extend(((4, remainder, 2), (6, remainder, 2)))
    return max(base + chords + edges - credit(outside, edges, multiple, retained_credit)
               for chords, cap, retained_credit in scenarios for edges in range(cap + 1))


def check_order(order):
    previous = PREVIOUS['check_order'](order)
    floor = previous['floor']
    cases = []
    for case in previous['cases']:
        results = []
        for row in case['surviving']:
            ceiling = min(row['new_ceiling'], coupled_cap(order - 6, case['length'], row['multiple'], row['endpoints']))
            results.append(dict(multiple=row['multiple'], endpoints=row['endpoints'], ceiling=ceiling))
        cases.append(dict(length=case['length'], prior=len(results),
                          removed=[row for row in results if row['ceiling'] < floor],
                          surviving=[row for row in results if row['ceiling'] >= floor]))
    return dict(order=order, floor=floor, cases=cases)


if __name__ == '__main__':
    orders = [check_order(order) for order in (48, 49)]
    assert [sum(len(case['surviving']) for case in row['cases']) for row in orders] == [16, 104]
    print(json.dumps(dict(authored_by='EPISTEME', orders=orders), indent=2))

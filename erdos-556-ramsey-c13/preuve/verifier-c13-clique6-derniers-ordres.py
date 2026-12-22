"""Check remaining ear counts using the independent marked-set bound."""

from functools import cache
import json
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
PRIOR = run_path(str(ROOT / 'verifier-c13-clique6-ordre46.py'))
COMPONENTS = run_path(str(ROOT / 'verifier-c13-clique6-composantes-marquees.py'))
BUDGET, long_cap, light_cap, profile_caps = (
    PRIOR[key] for key in ('BUDGET', 'long_cap', 'light_cap', 'profile_caps')
)
light_core_cap = COMPONENTS['light_core_cap']


@cache
def independent_cap(outside, multiple):
    light = outside - multiple
    product = multiple * light
    empty_cut = 2 * outside - 4 if outside >= 3 else outside
    empty = min(product, empty_cut) + light_cap(light)
    nonempty = max((
        min(product, 2 * outside + core_light - 6 * components)
        + light_core_cap(light, core_light, components)
        for components in range(1, min(multiple, light) // 3 + 1)
        for core_light in range(3 * components, light + 1)
    ), default=0)
    return max(empty, nonempty)


def check_order(order):
    exterior = order - 6
    floor = BUDGET(order)
    cases = []
    for length in range(11, exterior):
        outside = exterior - length - 1
        candidates = []
        for multiple in range(outside + 1):
            light = outside - multiple
            for endpoints in range(3):
                prior = long_cap(exterior, outside, multiple, endpoints)
                if prior < floor:
                    continue
                caps = profile_caps(length, outside, multiple, endpoints, prior)
                bonus = min(outside + 1, light + min(2, multiple) + 1, (9, 5, 3)[endpoints])
                edge_case = prior - 5 - (outside + bonus - 9) - 2
                stable_case = (15 + length + (8, 7, 2)[endpoints] + 4 * endpoints
                               + 4 * outside + 4 * multiple + 9 + 6 + independent_cap(outside, multiple))
                caps[2] = min(caps[2], max(edge_case, stable_case) if multiple >= 2 else stable_case)
                candidates.append(dict(multiple=multiple, endpoints=endpoints, ceiling=max(caps)))
        if candidates:
            cases.append(dict(length=length, prior=len(candidates), ceiling=max(x['ceiling'] for x in candidates),
                              surviving=[x for x in candidates if x['ceiling'] >= floor]))
    return dict(order=order, floor=floor, cases=cases)


if __name__ == '__main__':
    orders = [check_order(order) for order in (47, 48, 49)]
    assert [sum(len(case['surviving']) for case in row['cases']) for row in orders] == [0, 32, 120]
    print(json.dumps(dict(authored_by='EPISTEME', orders=orders), indent=2))

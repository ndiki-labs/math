"""Couple the cut-core budgets with forbidden incidences on the ear."""

from functools import cache
import json
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
PREVIOUS = run_path(str(ROOT / 'verifier-c13-clique6-derniers-ordres.py'))
COMPONENTS = PREVIOUS['COMPONENTS']
path_cap, light_cap, marked_caps, light_core_cap, reserve_credit = (
    COMPONENTS[key] for key in ('path_cap', 'light_cap', 'marked_caps', 'light_core_cap', 'reserve_credit')
)


@cache
def exterior_budget(outside, multiple):
    light = outside - multiple
    product = multiple * light
    best = 0
    for rich, cap in marked_caps(multiple):
        remaining = outside - 6 * rich
        peel = 2 * remaining - (4 if remaining >= 4 else 0)
        for edges in range(cap + 1):
            cut = min(product, peel)
            if multiple == 12 and edges >= 27:
                cut = min(cut, 2 * light)
            if multiple == 13 and edges >= 30:
                cut = min(cut, 3 * light)
            if light == 2 and multiple >= 6 and edges >= 2 * multiple - 2:
                cut = min(cut, 2 * multiple - 2)
            path_credit = 6 if edges > path_cap(multiple, 5) else 2 * (edges > path_cap(multiple, 4))
            best = max(best, cut + edges + light_cap(light) - max(18 * rich, path_credit))

    for components in range(1, min(multiple, light) // 3 + 1):
        for core_light in range(3 * components, light + 1):
            limit = light_core_cap(light, core_light, components)
            for attached in range(multiple - 2):
                residual = multiple - 3 - attached
                incident = 3 if attached == 1 else attached
                for rich, cap in marked_caps(residual):
                    if 3 * components + 6 * rich > multiple:
                        continue
                    for edges in range(cap + 1):
                        reserve = reserve_credit(residual, edges, light - core_light) if components == 1 else 0
                        cut = min(product, 2 * outside + core_light - 6 * components - max(12 * rich, reserve))
                        loss = 3 * components + 3 * core_light + 18 * rich
                        best = max(best, cut + 3 + incident + edges + limit - loss)
    return best


def check_order(order):
    previous = PREVIOUS['check_order'](order)
    cases = []
    for case in previous['cases']:
        length = case['length']
        outside = order - 7 - length
        rows = []
        for profile in case['surviving']:
            multiple, endpoints = profile['multiple'], profile['endpoints']
            endpoint_credit = 4 if length == 11 and endpoints == 2 else 0
            base = 15 + length + (8, 7, 2)[endpoints] + 4 * endpoints + 4 * outside + 4 * multiple + 9
            ceiling = min(profile['ceiling'], base + 8 + exterior_budget(outside, multiple)) - endpoint_credit
            rows.append(dict(**profile, new_ceiling=ceiling))
        if rows:
            cases.append(dict(length=length, prior=len(rows),
                              removed=[r for r in rows if r['new_ceiling'] < previous['floor']],
                              surviving=[r for r in rows if r['new_ceiling'] >= previous['floor']]))
    return dict(order=order, floor=previous['floor'], cases=cases)


if __name__ == '__main__':
    print(json.dumps(dict(authored_by='EPISTEME', orders=[check_order(order) for order in (48, 49)]), indent=2))

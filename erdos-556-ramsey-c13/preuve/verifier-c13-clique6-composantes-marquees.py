"""Check the K6 profiles using six-vertex marked components and light-core cuts."""

from functools import cache
import json
from math import comb
from pathlib import Path
from runpy import run_path

PRIOR = run_path(str(Path(__file__).with_name('verifier-c13-clique6-coeur.py')))
BUDGET, OLD_CAP, path_cap, light_cap, reserve_credit = (
    PRIOR[key] for key in ('BUDGET', 'cap', 'path_cap', 'light_cap', 'reserve_credit')
)


@cache
def sparse_component_cap(order):
    if not order:
        return 0
    ceiling = 0
    for size in range(1, order + 1):
        if size <= 5:
            component = comb(size, 2)
        elif size == 6:
            component = 11
        else:
            component = 2 * size - 2
        ceiling = max(ceiling, component + sparse_component_cap(order - size))
    return ceiling


def marked_caps(order):
    for rich in range(order // 6 + 1):
        yield rich, min(path_cap(order, 6), 15 * rich + sparse_component_cap(order - 6 * rich))


def light_core_cap(light, core_light, components):
    smallest = (core_light + components - 1) // components
    largest = core_light - 3 * (components - 1)
    cap = max(light_cap(light - size) + light - size + (3 if size == 3 else size // 2)
              for size in range(smallest, largest + 1))
    whole_core = (light_cap(light - core_light) + components * (light - core_light)
                  + (components * core_light + 3 * components) // 2)
    return min(light_cap(light), cap, whole_core)


@cache
def coupled(outside, multiple):
    light = outside - multiple
    best = 0
    for rich, cap in marked_caps(multiple):
        remaining = outside - 6 * rich
        peel_cap = 2 * remaining - (4 if remaining >= 4 else 0)
        for edges in range(cap + 1):
            cut = min(multiple * light, peel_cap)
            if multiple == 12 and edges >= 27:
                cut = min(cut, 2 * light)
            if multiple == 13 and edges >= 30:
                cut = min(cut, 3 * light)
            if light == 2 and multiple >= 6 and edges >= 2 * multiple - 2:
                cut = min(cut, 2 * multiple - 2)
            best = max(best, cut + edges + light_cap(light))

    for components in range(1, min(multiple, light) // 3 + 1):
        for core_light in range(3 * components, light + 1):
            light_limit = light_core_cap(light, core_light, components)
            for attached in range(multiple - 2):
                residual = multiple - 3 - attached
                incident = {0: 0, 1: 3}.get(attached, attached)
                for rich, cap in marked_caps(residual):
                    if 3 * components + 6 * rich > multiple:
                        continue
                    for edges in range(cap + 1):
                        reserve = reserve_credit(residual, edges, light - core_light) if components == 1 else 0
                        cut = 2 * outside + core_light - 6 * components - max(12 * rich, reserve)
                        best = max(best, min(multiple * light, cut) + 3 + incident + edges + light_limit)
    return best


def long_cap(exterior, outside, multiple, endpoints):
    light = outside - multiple
    first_attachments = (8, 7, 2)[endpoints]
    base = 25 + exterior + 4 * outside + first_attachments + 4 * (multiple + endpoints)
    bonus = min(outside + 1, light + min(2, multiple) + 1, (9, 5, 3)[endpoints])
    return min(OLD_CAP(exterior, outside, multiple, endpoints), base + bonus + coupled(outside, multiple))


def check_order(order):
    exterior = order - 6
    required = BUDGET(order)
    profiles = [(long_cap(exterior, outside, multiple, endpoints), exterior - outside - 1)
                for outside in range(exterior - 11)
                for multiple in range(outside + 1)
                for endpoints in range(3)]
    surviving = [length for ceiling, length in profiles if ceiling >= required]
    return dict(order=order, required=required,
                long_cap=max(ceiling for ceiling, _ in profiles),
                surviving_profiles=len(surviving),
                surviving_ear_lengths=sorted(set(surviving)))


if __name__ == '__main__':
    orders = [check_order(order) for order in range(38, 50)]
    closed = [row['order'] for row in orders if not row['surviving_profiles']]
    assert closed == list(range(38, 45))
    print(json.dumps(dict(authored_by='EPISTEME', closed=closed, orders=orders), indent=2))

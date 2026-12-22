"""Verify the sixteen residual order-45 K6 profiles by their chord weight."""

import json
from pathlib import Path
from runpy import run_path

PRIOR = run_path(str(Path(__file__).with_name('verifier-c13-clique6-composantes-marquees.py')))
BUDGET, long_cap, light_cap = (PRIOR[key] for key in ('BUDGET', 'long_cap', 'light_cap'))

CHORD_GROUPS = {
    1: (),
    2: (((0, 2), (1, 0)), ((0, 1), (2, 0))),
    3: (((0, 3), (1, 1)), ((0, 2), (2, 1)), ((1, 2), (3, 0)), ((0, 1), (2, 0))),
    4: (((0, 4), (1, 2), (2, 0)), ((0, 3), (1, 1), (3, 0)), ((0, 2), (2, 1), (4, 0)),
        ((1, 3), (3, 1))),
}


def chord_cap(weight):
    used = set()
    capacity = (weight + 1) * (weight + 2) // 2
    for group in CHORD_GROUPS[weight]:
        for i, (a, c) in enumerate(group):
            assert (a, c) not in used and a + c <= weight
            used.add((a, c))
            for b, d in group[i + 1:]:
                assert a < b and c > d and 6 <= 13 - (b - a) - (c - d) <= 10
        capacity -= len(group) - 1
    return capacity


def profile_caps(exterior, outside, multiple, endpoints, prior_cap):
    light = outside - multiple
    first_attachments = (8, 7, 2)[endpoints]
    bonus = min(outside + 1, light + min(2, multiple) + 1, (9, 5, 3)[endpoints])
    base = 25 + exterior + 4 * outside + first_attachments + 4 * (multiple + endpoints) + bonus
    cut = min(multiple * light, 2 * outside + max(0, light - 6))
    with_chords = [prior_cap - (11 - chord_cap(weight)) for weight in CHORD_GROUPS]
    no_path_two = multiple // 2 + light + light_cap(light)
    no_path_one = cut + light_cap(light)
    return [
        with_chords[0],
        max(with_chords[1] - 4, min(with_chords[1], base - (11 - chord_cap(2)) + no_path_two)),
        max(with_chords[2] - 4, min(with_chords[2], base - (11 - chord_cap(3)) + no_path_one)),
        with_chords[3] - 2 * multiple,
    ]


def verify():
    order = 45
    exterior = order - 6
    required = BUDGET(order)
    profiles = []
    for outside in range(exterior - 11):
        for multiple in range(outside + 1):
            for endpoints in range(3):
                prior_cap = long_cap(exterior, outside, multiple, endpoints)
                if prior_cap < required:
                    continue
                assert exterior - outside - 1 == 11
                caps = profile_caps(exterior, outside, multiple, endpoints, prior_cap)
                profiles.append(dict(multiple=multiple, light=outside-multiple, multiple_endpoints=endpoints,
                                     prior_cap=prior_cap, caps_by_maximum_chord_weight=caps))
    ceiling_by_weight = [max(row['caps_by_maximum_chord_weight'][i] for row in profiles) for i in range(4)]
    assert len(profiles) == 16 and max(ceiling_by_weight) < required
    return dict(authored_by='EPISTEME', order=order, required=required, prior_profiles=len(profiles),
                chord_caps=[chord_cap(weight) for weight in CHORD_GROUPS],
                ceiling_by_maximum_chord_weight=ceiling_by_weight, ceiling=max(ceiling_by_weight),
                profiles=profiles)


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))

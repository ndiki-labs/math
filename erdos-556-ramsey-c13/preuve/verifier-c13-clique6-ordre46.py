"""Verify the coupled incidence budgets for both order-46 K6 ear lengths."""

import json
from pathlib import Path
from runpy import run_path

PRIOR = run_path(str(Path(__file__).with_name('verifier-c13-clique6-ordre45.py')))
BUDGET, long_cap, light_cap, chord_cap, CHORD_GROUPS = (
    PRIOR[name] for name in ('BUDGET', 'long_cap', 'light_cap', 'chord_cap', 'CHORD_GROUPS')
)
CHORD_CAPS = [chord_cap(weight) for weight in CHORD_GROUPS]


def profile_caps(length, outside, multiple, endpoints, prior_cap):
    light = outside - multiple
    bonus = min(outside + 1, light + min(2, multiple) + 1, (9, 5, 3)[endpoints])
    incidence_gain = outside + bonus - 9
    caps = [prior_cap - (11 - chords) - incidence_gain for chords in CHORD_CAPS]
    first_attachments = (8, 7, 2)[endpoints]
    base = 15 + length + first_attachments + 4 * endpoints + 4 * outside + 4 * multiple + 9
    cut = min(multiple * light, 2 * outside + max(0, light - 6))
    no_path_two = multiple // 2 + light + light_cap(light)
    no_path_one = cut + light_cap(light)
    return [
        caps[0],
        max(caps[1] - 2, min(caps[1], base + CHORD_CAPS[1] + no_path_two)),
        max(caps[2] - 2, min(caps[2], base + CHORD_CAPS[2] + no_path_one)),
        caps[3] - multiple,
    ]


def check_length(exterior, required, length):
    for groups in CHORD_GROUPS.values():
        for group in groups:
            for i, (a, c) in enumerate(group):
                for b, d in group[i + 1:]:
                    assert 6 <= length + 2 - (b - a) - (c - d) < length

    outside = exterior - length - 1
    profiles = []
    for multiple in range(outside + 1):
        for endpoints in range(3):
            prior_cap = long_cap(exterior, outside, multiple, endpoints)
            caps = profile_caps(length, outside, multiple, endpoints, prior_cap)
            profiles.append(dict(multiple=multiple, light=outside - multiple, multiple_endpoints=endpoints,
                                 prior_cap=prior_cap, caps_by_maximum_chord_weight=caps))
    ceilings = [max(row['caps_by_maximum_chord_weight'][i] for row in profiles) for i in range(4)]
    return dict(length=length, outside=outside, prior_count=sum(row['prior_cap'] >= required for row in profiles),
                ceilings=ceilings, ceiling=max(ceilings), profiles=profiles)


def verify():
    order = 46
    exterior = order - 6
    required = BUDGET(order)
    cases = [check_length(exterior, required, length) for length in (11, 12)]
    assert [row['prior_count'] for row in cases] == [82, 6]
    assert all(row['ceiling'] < required for row in cases)
    for outside in range(exterior - 13):
        assert all(long_cap(exterior, outside, multiple, endpoints) < required
                   for multiple in range(outside + 1) for endpoints in range(3))
    return dict(authored_by='EPISTEME', order=order, required=required, chord_caps=CHORD_CAPS, cases=cases)


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))

"""Check the cycles and the two last pentagons at order 45."""

from hashlib import sha256
import json
from math import comb
from pathlib import Path
from runpy import run_path


PREVIOUS = run_path(str(Path(__file__).with_name('verifier-c13-pentagones44.py')))
ORDER = 45
REQUIRED = PREVIOUS['BUDGET'](ORDER)


def cycle_budget(cycles):
    pentagons = cycles.count(5)
    return PREVIOUS['CYCLE_BUDGET'](cycles) - comb(pentagons, 2) + pentagons // 2


def saving(a, b, good, defects):
    result = good - 1 if good >= 5 else 0
    if a >= 5:
        fifth = defects // (a - 4)
        first = defects // a
        if b - 2 * fifth >= 3 and b - fifth - first >= 4:
            result = max(result, 4)
    return result


def profiles(cycles, size, lower):
    outside = cycle_budget(cycles)
    count = len(cycles)
    for a in range(max(0, size - 20), size // 2 + 1):
        b = size - a
        base = a * b + outside + 2 * size * count
        max_defects = min(a * b - lower, base - REQUIRED)
        if max(cycles) > 11:
            if max_defects >= 0:
                yield base, 0
            continue
        for p in range(a + 1):
            left = p * max(0, (b - 4) // 2 + 1)
            for q in range(b + 1):
                right = q * max(0, (a - 4) // 2 + 1)
                minimum = max(left, right, left + right - p * q)
                for defects in range(minimum, max_defects + 1):
                    if (a, b, p, q) == (10, 10, 6, 6) and defects <= 27:
                        # Four high-degree vertices have at most three defects
                        # in total. One additional vertex has at most four.
                        gain = max(saving(a,b,a-p,defects), 3) + max(saving(b,a,b-q,defects), 3)
                    else:
                        gain = saving(a,b,a-p,defects) + saving(b,a,b-q,defects)
                    yield base - defects - count * gain, defects


def dense_two_cycle_ceiling(max_defects):
    ceiling = 0
    for a in range(15, 18):
        b = 35 - a
        for p in range(max_defects // 5 + 1):
            for q in range(max_defects // 5 + 1):
                defects = max(5 * p, 5 * q, 5 * (p + q) - p * q)
                if defects <= max_defects:
                    assert min(a - p, b - q) >= 10
                    cut = max(a - p, b - q) + 1 + 2 * (p + q)
                    ceiling = max(ceiling, a * b - defects + cycle_budget((5,5)) + 2 * cut)
    return ceiling


def verify():
    size = ORDER - 5
    frontier = [(size, REQUIRED - 5 - 2 * size, (5,))]
    ceilings = {}
    surviving = set()
    for_two = 0
    while frontier:
        size, lower, cycles = frontier.pop()
        if len(cycles) >= 2:
            for ceiling, defects in profiles(cycles, size, lower):
                ceilings[cycles] = max(ceilings.get(cycles, 0), ceiling)
                if ceiling >= REQUIRED:
                    surviving.add(cycles)
                    for_two = max(for_two, defects)
        for girth in range(cycles[-1], size + 1, 2):
            rest = size - girth
            if girth != 13 and lower <= girth + 2 * rest + rest ** 2 // 4:
                frontier.append((rest, lower - girth - 2 * rest, cycles + (girth,)))

    assert surviving == {(5,5)} and for_two == 26
    # For two pentagons the old loose budget forces a bipartition of
    # sizes 15+20, 16+19 or 17+18 by independence number at most 20.
    final = dense_two_cycle_ceiling(for_two)
    assert final < REQUIRED
    other = max(value for cycles, value in ceilings.items() if cycles != (5, 5))
    assert other < REQUIRED
    return dict(order=ORDER, required=REQUIRED, maximum_defects_after_two=for_two,
                ceiling_after_two=final, ceiling_other_sequences=other,
                sequence_ceilings=[
                    dict(cycles=cycles, ceiling=ceilings[cycles])
                    for cycles in sorted(ceilings)])


if __name__ == '__main__':
    print(json.dumps(dict(authored_by='EPISTEME',
                          source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          verified=verify()), indent=2))

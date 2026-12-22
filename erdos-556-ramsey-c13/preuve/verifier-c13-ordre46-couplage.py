"""Check the order-46 couplings and prescribed paths in the bipartite remainder."""

from functools import lru_cache
from hashlib import sha256
import json
from math import comb
from pathlib import Path
from runpy import run_path


PREVIOUS = run_path(str(Path(__file__).with_name('verifier-c13-ordre45-coupes.py')))
ORDER = 46
REQUIRED = PREVIOUS['PREVIOUS']['BUDGET'](ORDER)


def cycle_budget(cycles):
    pentagons = cycles.count(5)
    best = 0
    for heavy in range(pentagons // 2 + 1):
        untouched = comb(pentagons - 2 * heavy, 2)
        touched = comb(pentagons, 2) - heavy - untouched
        best = max(best, 10 * heavy + 7 * untouched + 6 * touched)
    other = PREVIOUS['cycle_budget'](cycles) - 8 * comb(pentagons, 2) - 2 * (pentagons // 2)
    return other + best


def defect_floor(p, q, left_threshold, right_threshold):
    left = p * max(0, left_threshold + 1)
    right = q * max(0, right_threshold + 1)
    return max(left, right, left + right - p * q)


@lru_cache(maxsize=None)
def cross_cut(a, b, defects):
    """Bound the cut to one removed cycle of length at most nine."""
    bound = 2 * (a + b)
    if min(a, b) < 5:
        return bound
    for left in range((b - 4) // 2 + 1):
        for right in range((a - 4) // 2 + 1):
            worst = 0
            for p in range(min(a, defects // (left + 1)) + 1):
                for q in range(min(b, defects // (right + 1)) + 1):
                    if defect_floor(p, q, left, right) > defects:
                        continue
                    good_a, good_b = a - p, b - q
                    cap_a = good_a + 1 if good_a >= 5 else 2 * good_a
                    cap_b = good_b + 1 if good_b >= 5 else 2 * good_b
                    crosses = (b - 2 * left >= 6 and good_a >= max(6, right + 2)
                               or a - 2 * right >= 6 and good_b >= max(6, left + 2))
                    usable = max(cap_a, cap_b) if crosses else cap_a + cap_b
                    worst = max(worst, 2 * (p + q) + usable)
            bound = min(bound, worst)
    return bound


def same_side_savings(a, b, max_defects):
    left = (b - 4) // 2
    right = (a - 4) // 2
    savings = {}
    for p in range(a + 1):
        for q in range(b + 1):
            minimum = defect_floor(p, q, left, right)
            for defects in range(minimum, max_defects + 1):
                save = (PREVIOUS['saving'](a, b, a - p, defects)
                        + PREVIOUS['saving'](b, a, b - q, defects))
                savings[defects] = min(savings.get(defects, a + b), save)
    return savings


def remainder_budget(cycles, size, floor):
    count = len(cycles)
    outside = cycle_budget(cycles)
    for a in range(max(0, size - 20), size // 2 + 1):
        b = size - a
        base = a * b + outside + 2 * size * count
        max_defects = min(a * b - floor, base - REQUIRED)
        if max_defects < 0:
            continue
        if max(cycles) <= 11:
            savings = same_side_savings(a, b, max_defects)
        else:
            savings = dict.fromkeys(range(max_defects + 1), 0)
        for defects, save in savings.items():
            cross = cross_cut(a, b, defects)
            cap = a * b - defects + outside + sum(cross if g <= 9 else 2 * size for g in cycles)
            cap = min(base - defects - count * save, cap)
            corrected = cap
            if a * b - defects > 4 * size:
                # A subgraph has minimum degree five, hence a nine-edge
                # path. Its length-eight windows have disjoint endpoint pairs.
                corrected = min(cap, base - defects - 2 * cycles.count(5))
            yield a, b, defects, cap, corrected


def verify():
    size = ORDER - 5
    frontier = [(size, REQUIRED - 5 - 2 * size, (5,))]
    ceilings = {}
    equality = []
    while frontier:
        size, floor, cycles = frontier.pop()
        if len(cycles) >= 2:
            for a, b, defects, bound, final in remainder_budget(cycles, size, floor):
                ceilings[cycles] = max(ceilings.get(cycles, 0), final)
                if bound >= REQUIRED:
                    equality.append(dict(cycles=cycles, sides=[a, b], defects=defects,
                                         ceiling=bound, corrected_ceiling=final))
        for girth in range(cycles[-1], size + 1, 2):
            rest = size - girth
            if girth != 13 and floor <= girth + 2 * rest + rest ** 2 // 4:
                frontier.append((rest, floor - girth - 2 * rest, cycles + (girth,)))
    assert len(equality) == 7 and all(row['cycles'] == (5, 5, 5, 5) for row in equality)
    assert max(ceilings.values()) < REQUIRED
    return dict(order=ORDER, required=REQUIRED, ceiling=max(ceilings.values()),
                provisional_equality=equality, sequence_ceilings=[
                    dict(cycles=cycles, ceiling=ceilings[cycles]) for cycles in sorted(ceilings)])


if __name__ == '__main__':
    print(json.dumps(dict(authored_by='EPISTEME',
                          source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          verified=verify()), indent=2))

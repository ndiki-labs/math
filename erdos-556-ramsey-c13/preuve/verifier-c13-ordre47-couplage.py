"""Check order-47 cycle cuts and the attachment budgets in the bipartite remainder."""

from functools import lru_cache
from hashlib import sha256
import json
from math import comb
from pathlib import Path
from runpy import run_path


PREVIOUS = run_path(str(Path(__file__).with_name('verifier-c13-ordre46-couplage.py')))
ORDER = 47
REQUIRED = PREVIOUS['PREVIOUS']['PREVIOUS']['BUDGET'](ORDER)


def cycle_budget(cycles):
    pentagons, heptagons = cycles.count(5), cycles.count(7)
    short = (5,) * pentagons + (7,) * heptagons
    other = PREVIOUS['cycle_budget'](cycles) - PREVIOUS['cycle_budget'](short)
    best = 0
    for p in range(pentagons // 2 + 1):
        for h in range(heptagons // 2 + 1):
            for mixed in range(min(pentagons - 2 * p, heptagons - 2 * h) + 1):
                a, b = pentagons - 2 * p - mixed, heptagons - 2 * h - mixed
                inside = 10 * p + 14 * (mixed + h)
                inside += 7 * comb(a, 2) + 6 * (comb(pentagons, 2) - p - comb(a, 2))
                inside += 10 * a * b + 9 * (pentagons * heptagons - mixed - a * b)
                inside += 11 * comb(b, 2) + 10 * (comb(heptagons, 2) - h - comb(b, 2))
                best = max(best, inside)
    return other + sum(short) + best


def disjoint_endpoint_pairs(size, edges):
    if not size or not edges:
        return 0
    vertices = 2 * ((edges - 1) // size + 1)
    blocks, tail = divmod(vertices, 12)
    return 6 * blocks + (5 if tail >= 10 else max(0, min(4, tail - 4)))


@lru_cache(maxsize=None)
def cuts_less_attachment_loss(count, pairs):
    best = 0
    all_cuts = comb(count, 2)
    for overlap in range(count + 1):
        for outside in range(count - overlap + 1):
            exclusive = count - overlap - outside
            loss = count + outside - overlap
            for first in range(exclusive + 1):
                small = comb(overlap, 2) + overlap * exclusive + first * (exclusive - first)
                large = all_cuts - small
                for heavy in range(min(count // 2, large) + 1):
                    seven = min(large - heavy, comb(count - 2 * heavy, 2))
                    six = large - heavy - seven
                    best = max(best, 10 * heavy + 7 * seven + 6 * six + small - pairs * loss)
    return best


def side_cap(order, nonhelpers, low):
    helpers = order - nonhelpers
    others = nonhelpers - low
    if helpers >= 6:
        return 2 * low + max(order - low, 2)
    if helpers == 5:
        return 2 * low + order - low + 1
    if helpers == 4:
        return 2 * low + min(2 * helpers + max(2, others), order - low + helpers)
    if helpers == 3:
        return 2 * low + 2 * helpers + others + 1
    return 2 * order


def joined_side(order, nonhelpers, low, individual):
    helpers = order - nonhelpers
    if helpers >= 6:
        return 4 * low + max(order - low, 4)
    if helpers >= 4:
        return 4 * (helpers + low) + max(nonhelpers - low, 4)
    return 2 * individual


@lru_cache(maxsize=None)
def two_pentagon_attachments(a, b, defects, cut, transversal):
    offset = 6 if transversal else 5
    extra = 3 if transversal else 2
    ha, hb = (b - offset) // 2, (a - offset) // 2
    sa, sb = b - ha - extra + 1, a - hb - extra + 1
    if cut:
        sa, sb = min(sa, (b - 1) // 2), min(sb, (a - 1) // 2)
    worst = 0
    for p in range(min(a, defects // (ha + 1)) + 1):
        for q in range(min(b, defects // (hb + 1)) + 1):
            for r in range(min(p, defects // sa) + 1):
                left = p * (ha + 1) + r * (sa - ha - 1)
                if left > defects:
                    continue
                for s in range(min(q, defects // sb) + 1):
                    right = q * (hb + 1) + s * (sb - hb - 1)
                    floor = max(left, right, left + right - p * q)
                    if floor > defects:
                        continue
                    cap_a, cap_b = side_cap(a, p, r), side_cap(b, q, s)
                    cap = 2 * (cap_a + cap_b)
                    if cut:
                        cap = min(cap, joined_side(a, p, r, cap_a) + joined_side(b, q, s, cap_b))
                    crosses = (transversal and a - p >= 6 and b - q >= 6
                               and defects - floor < (a - p - 2) * (b - q))
                    if crosses:
                        if cut >= 2:
                            cap = min(cap, 4 * (r + s) + max(a - r, b - s, 4))
                        else:
                            cap = min(cap, 4 * (r + s) + 2 * max(a - r, b - s, 2))
                    worst = max(worst, cap)
    return worst


def remainder_budget(cycles, size, floor):
    count = len(cycles)
    outside = cycle_budget(cycles)
    for a in range(max(0, size - 20), size // 2 + 1):
        b = size - a
        base = a * b + outside + 2 * size * count
        max_defects = min(a * b - floor, base - REQUIRED)
        if max_defects < 0:
            continue
        savings = (PREVIOUS['same_side_savings'](a, b, max_defects) if max(cycles) <= 11
                   else dict.fromkeys(range(max_defects + 1), 0))
        for defects, save in savings.items():
            edges = a * b - defects
            cross = PREVIOUS['cross_cut'](a, b, defects)
            cap = min(base - defects - count * save,
                      edges + outside + sum(cross if g <= 9 else 2 * size for g in cycles))
            if edges > 4 * size:
                cap = min(cap, base - defects - 2 * cycles.count(5))
            independent_of_cuts = cap
            if cycles.count(5) == count:
                pairs = disjoint_endpoint_pairs(size, edges)
                cap = min(cap, edges + 5 * count + 2 * size * count
                          + cuts_less_attachment_loss(count, pairs))
            if cap < REQUIRED or cycles != (5, 5):
                yield cap, None
                continue
            for cut in (0, 1, 10):
                support = min(two_pentagon_attachments(a, b, defects, cut, mode)
                              for mode in (False, True))
                fixed = min(cap, independent_of_cuts - 10 + cut, edges + 10 + cut + support)
                handoff = dict(sides=[a, b], defects=defects, cut_ceiling=cut, ceiling=fixed)
                yield fixed, handoff


def verify():
    size = ORDER - 5
    frontier = [(size, REQUIRED - 5 - 2 * size, (5,))]
    ceilings, boundary = {}, []
    while frontier:
        size, floor, cycles = frontier.pop()
        if len(cycles) >= 2:
            for cap, row in remainder_budget(cycles, size, floor):
                if cap >= REQUIRED:
                    assert cycles == (5, 5) and row is not None, (cycles, cap)
                    assert row['defects'] <= 1 and row['cut_ceiling'] <= 1, row
                    boundary.append(row)
                else:
                    ceilings[cycles] = max(ceilings.get(cycles, 0), cap)
        for girth in range(cycles[-1], size + 1, 2):
            rest = size - girth
            if girth != 13 and floor <= girth + 2 * rest + rest ** 2 // 4:
                frontier.append((rest, floor - girth - 2 * rest, cycles + (girth,)))
    assert len(boundary) == 6
    return dict(order=ORDER, required=REQUIRED, integer_ceiling=max(ceilings.values()),
                two_connectedness_profiles=boundary, sequence_ceilings=[
                    dict(cycles=cycles, ceiling=ceilings[cycles]) for cycles in sorted(ceilings)])


if __name__ == "__main__":
    print(json.dumps(dict(authored_by="EPISTEME",
                          source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          verified=verify()), indent=2))

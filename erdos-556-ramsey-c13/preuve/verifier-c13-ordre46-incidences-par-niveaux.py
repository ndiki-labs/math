"""Vérifier les plafonds du triangle de C13 à partir des positions d’oreille."""

from functools import cache
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
from runpy import run_path
from sys import argv

ROOT = Path(__file__).parent
MOTIF = run_path(str(ROOT / "verifier-c13-ordre46-motifs-ancrages-fixes.py"))
EAR = MOTIF["EAR"]
ROUTES = MOTIF["BASE"]["ROUTES"]
CHORDS = MOTIF["BASE"]["CHORDS"]
RETURN_LENGTHS = tuple((length,) for length in range(1, 9)) + ((2, 4, 6, 8),)


def rest(size):
    return EAR["rest"](3, size)


@cache
def pair_caps(length, a, c, left, right, extra=None):
    first_anchor = length + 1
    anchors = range(first_anchor, first_anchor + 3)
    edges = list(zip(range(length), range(1, length + 1), strict=True))
    edges.extend(combinations(anchors, 2))
    edges.extend((i, first_anchor + key) for i, labels in ((0, left), (length, right)) for key in labels)
    if a >= 0:
        edges.append((a, length - c))
    if extra is not None:
        edges.append(extra)
    graph = [set() for _ in range(length + 4)]
    for i, j in edges:
        graph[i].add(j)
        graph[j].add(i)
    paths = ROUTES["route_lengths"](graph)
    if any(paths[i][j] & (1 << 12) for i, j in edges):
        return None

    conflicts = [0] * len(graph)
    for i, j in combinations(range(len(graph)), 2):
        forbidden = bool(paths[i][j] & (1 << 11))
        if j < first_anchor:
            forbidden |= 9 <= length - (j - i) + 2 < length
        elif i < first_anchor:
            forbidden |= any(
                9 <= distance + 1 < length
                for distances, ends in zip(EAR["paths"](length, a, c)[i], (left, right), strict=True)
                for distance in distances if any(first_anchor + key != j for key in ends)
            )
        if forbidden:
            conflicts[i] |= 1 << j
            conflicts[j] |= 1 << i

    supports = ([], [])

    def collect(remaining, mask, anchor_count):
        supports[int(anchor_count == 2)].append((mask.bit_count(), mask))
        while remaining:
            bit = remaining & -remaining
            remaining ^= bit
            vertex = bit.bit_length() - 1
            used = anchor_count + (vertex >= first_anchor)
            if used <= 2:
                collect(remaining & ~conflicts[vertex], mask | bit, used)

    collect((1 << len(graph)) - 1, 0, 0)
    for rows in supports:
        rows.sort(reverse=True)

    def combined(first, second, banned):
        if not first or not second:
            return -1
        best = -1
        for size, mask in first:
            if size + second[0][0] <= best:
                break
            invalid = 0
            while mask:
                bit = mask & -mask
                invalid |= banned[bit.bit_length() - 1]
                mask ^= bit
            for other_size, other in second:
                if size + other_size <= best:
                    break
                if not invalid & other:
                    best = size + other_size
                    break
        return best

    results = []
    for lengths in RETURN_LENGTHS:
        slots = sum(1 << (11 - r) for r in lengths)
        banned = tuple(sum(1 << j for j in range(len(graph)) if row[j] & slots) for row in paths)
        results.append(tuple(combined(supports[i], supports[j], banned) for i, j in ((0, 0), (0, 1), (1, 1))))
    return tuple(results)


@cache
def induced_ceiling(n, count, paths):
    if not count:
        return rest(n)
    edge, two = paths[:2]
    outside = n - count
    ceiling = rest(n)
    if not two:
        ceiling = min(ceiling, rest(outside) + outside + (count // 2 if edge else 0))
    elif not edge:
        ceiling = min(ceiling, rest(outside) + count * outside)
    for length, allowed in enumerate(paths[2:], 3):
        if not allowed:
            copies, tail = divmod(count, length)
            ceiling = min(ceiling, copies * comb(length, 2) + comb(tail, 2) + count * outside + rest(outside))
    return ceiling


@cache
def levels(n, marks, low, high, caps, ceiling):
    lights = n - marks
    table = []
    for threshold in range(1, max(low, high) + 1):
        allowed = tuple(tuple(cap >= 2 * threshold for cap in row) for row in caps[:8])
        by_class = tuple(zip(*allowed, strict=True))
        combined = tuple(map(any, allowed))
        best = [0] * (ceiling + 1)
        for i, j in product(range((lights if threshold <= low else 0) + 1),
                            range((marks if threshold <= high else 0) + 1)):
            bound = min(ceiling, induced_ceiling(n, i, by_class[0]), induced_ceiling(n, j, by_class[2]))
            if i and j:
                bound = min(bound, induced_ceiling(n, i + j, combined))
            best[bound] = max(best[bound], i + j)
        for e in range(ceiling - 1, -1, -1):
            best[e] = max(best[e], best[e + 1])
        table.append(tuple(best))
    return tuple(table)


def cap_at_pivot(n, edges, maximum, pair, current):
    isolates = max(k for k in range(n + 1) if edges <= rest(n - k))
    few_attachments = max(0, min((edges - rest(n - k - 1) - 1) // k for k in range(1, n)))
    return max(
        sum(min(count, n - few_attachments if i > max(0, pair - a) else n, isolates if i > a else n)
            for i, count in enumerate(current, 1))
        for a in range(maximum + 1)
    )


def cap_in_bipartite_remainder(n, edges, pair, fallback):
    bounds = []
    for a in range(1, n // 2 + 1):
        b = n - a
        defects = a * b - edges
        if defects < 0:
            continue
        if a - defects >= 2 and a - defects // 3 >= 4 and a >= 9:
            bounds.append(a * pair // 2 + b * pair // 2)
        else:
            bounds.append(fallback)
    return max(bounds, default=0)


@cache
def remainder_budget(n, marks, low, high, caps):
    lights = n - marks
    short = EAR["short_circumference"](3, n)
    ceiling = min(rest(n), max(n * n // 4, short))
    table = levels(n, marks, low, high, caps, ceiling)
    maximum = max(low if lights else 0, high if marks else 0)
    usable = (lights >= 2, bool(lights and marks), marks >= 2)
    pair = max((cap for cap, valid in zip(caps[1], usable, strict=True) if valid), default=0)
    even_pair = max((cap for cap, valid in zip(caps[-1], usable, strict=True) if valid), default=0)

    best = 0
    for edges in range(ceiling + 1):
        current = tuple(row[edges] for row in table)
        bound = sum(current)
        if edges:
            bound = min(bound, cap_at_pivot(n, edges, maximum, pair, current))
        if edges > max((n - 1) ** 2 // 4 + 1, short):
            bound = min(bound, cap_in_bipartite_remainder(n, edges, even_pair, bound))
        best = max(best, edges + bound)
    return best


@cache
def chord_options(length, a, c):
    first = (a, length - c)
    return tuple((i, j) for i in range(length - 1) for j in range(i + 2, length + 1)
                 if i + length - j <= a + c and (i, j) != first
                 and not CHORDS["single_forbidden"](length, (i, j))
                 and not CHORDS["pair_forbidden"](length, first, (i, j)))


def refine_chords(length, a, c, left, right, base, chords, other, remainder, floor):
    if a < 0 or base + 1 + other >= floor:
        return None
    best = base + 1 + other
    options = chord_options(length, a, c)
    while options:
        remaining = []
        for edge in options:
            caps = pair_caps(length, a, c, left, right, edge)
            if caps is None:
                continue
            counts = 1 + sum(not CHORDS["pair_forbidden"](length, edge, other) for other in options)
            bound = base + min(chords, counts) + remainder(caps)
            if bound >= floor:
                remaining.append(edge)
            else:
                best = max(best, bound)
        if len(remaining) == len(options):
            return None
        options = tuple(remaining)
    return best


def profile(order, length, marks, floor):
    n = order - length - 4
    best = 0
    for skip in range(-1, 8):
        for (a, c), flags in product(CHORDS["offsets"](skip), product((False, True), repeat=2)):
            chords = CHORDS["ceiling"](length, a, c)
            if chords is None:
                continue
            fixed = 3 + length + chords + EAR["clique_incidence"](3, length, a, c, *flags)
            coarse = fixed + EAR["remainder_ceiling"](3, length, a, c, n, marks, *flags)
            if coarse < floor:
                best = max(best, coarse)
                continue
            for left, right in MOTIF["ends_for"](3, *flags):
                result = MOTIF["candidate_bounds"](3, length, a, c, left, right)
                if result is None:
                    continue
                incidence, low, high, *_ = result
                if marks and high < 0:
                    continue
                initial = min(fixed - chords, 3 + length + incidence)
                caps = pair_caps(length, a, c, left, right)
                if caps is None:
                    continue
                other = remainder_budget(n, marks, low, high, caps)
                bound = initial + chords + other
                if bound >= floor:
                    bound = refine_chords(length, a, c, left, right, initial, chords, other,
                                          lambda bounds: remainder_budget(n, marks, low, high, bounds), floor)
                    if bound is None:
                        return None
                best = max(best, bound)
    return best


def verify(previous):
    assert (previous["order"], previous["floor"], previous["clique"]) == (46, 386, 3)
    profiles = [(row["length"], row["marked"]) for row in previous["residual"]]
    assert profiles == [(11, i) for i in range(25)] + [(12, i) for i in (*range(4), *range(14, 18))]
    closed = []
    for length, marks in profiles:
        bound = profile(46, length, marks, 386)
        assert bound is not None and bound < 386, (length, marks, bound)
        closed.append(dict(length=length, marked=marks, ceiling=bound))
    assert max(row["ceiling"] for row in closed) == 385
    return dict(authored_by="EPISTEME", order=46, floor=386, clique=3,
                excluded=closed, residual=[])


if __name__ == "__main__":
    print(json.dumps(verify(json.loads(Path(argv[1]).read_bytes())), ensure_ascii=False, indent=2))

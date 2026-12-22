"""Vérifier les plafonds du triangle de C13 à partir des positions d’oreille."""

from functools import cache
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
MOTIF = run_path(str(ROOT / "verifier-c13-ordre46-motifs-ancrages-fixes.py"))
EAR = MOTIF["EAR"]
ROUTES = MOTIF["BASE"]["ROUTES"]
CHORDS = MOTIF["BASE"]["CHORDS"]
RETURN_LENGTHS = tuple((length,) for length in range(1, 12)) + ((2, 4), (2, 4, 6), (2, 4, 6, 8))


def rest(size):
    return EAR["rest"](3, size)


@cache
def motif_paths(length, a, c, left, right, extra=None, contact=None):
    anchor = length + 1
    triangle = tuple(range(anchor, anchor + 3))
    edges = list(zip(range(length), range(1, length + 1), strict=True))
    edges.extend(combinations(triangle, 2))
    edges.extend((i, anchor + label) for i, labels in ((0, left), (length, right)) for label in labels)
    if a >= 0:
        edges.append((a, length - c))
    if extra is not None:
        edges.append(extra)
    if contact is not None:
        edges.append(contact)
    graph = [set() for _ in range(length + 4)]
    for i, j in edges:
        graph[i].add(j)
        graph[j].add(i)
    return edges, graph, ROUTES["route_lengths"](graph)


@cache
def ear_incidence(length, a, c, left, right, extra=None, contact=None):
    anchor = length + 1
    edges, graph, paths = motif_paths(length, a, c, left, right, extra, contact)
    if any(paths[i][j] & (1 << 12) for i, j in edges):
        return -1
    walks = EAR["paths"](length, a, c)
    states = []
    ends = ((0, left), (length, right))
    for x in range(1, length):
        available = tuple(j for j in range(3) if not paths[x][anchor + j] & (1 << 12)
            and not any(9 <= distance < length for side in range(2) for distance in walks[x][side]
                        if any(label != j for label in ends[side][1])))
        endpoint_masks = tuple(sum(1 << label for label in labels)
                               for end, labels in ends if end in graph[x])
        masks = (sum(1 << j for j in group)
                 for size in (2, 1, 0) for group in combinations(available, size))
        states.append(tuple(mask for mask in masks
                            if all((mask & end).bit_count() < 2 for end in endpoint_masks)))
    if contact is not None:
        position, label = contact
        states[position - 1] = tuple(mask for mask in states[position - 1] if mask & (1 << (label - anchor)))
        if not states[position - 1]:
            return -1
    bad_distances = tuple(d for d in range(1, length) if 9 <= d + 2 < length or d in (9, 10))
    suffix = [0] * (length)
    for i in range(length - 2, -1, -1):
        suffix[i] = suffix[i + 1] + states[i][0].bit_count()

    chosen = []
    best = -1

    def visit(i, total):
        nonlocal best
        if total + suffix[i] <= best:
            return
        if i == len(states):
            best = total
            return
        for mask in states[i]:
            if mask and any(old and (
                    (i + 1 in graph[j + 1] and (mask & old).bit_count() >= 2)
                    or (i - j == 11 and mask & old)
                    or (i - j in bad_distances and (mask | old).bit_count() >= 2)
                    ) for j, old in enumerate(chosen)):
                continue
            chosen.append(mask)
            visit(i + 1, total + mask.bit_count())
            chosen.pop()

    visit(0, 0)
    return len(left) + len(right) + best if best >= 0 else -1


@cache
def pair_caps(length, a, c, left, right, extra=None, contact=None):
    first_anchor = length + 1
    edges, graph, paths = motif_paths(length, a, c, left, right, extra, contact)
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
    triangles = [tuple((1 << i) | (1 << j) for i,j in combinations(neighbours, 2) if i in graph[j])
                 for neighbours in graph]
    edge_masks = tuple((1 << i) | (1 << j) for i,j in edges)

    def collect(remaining, mask, anchor_count):
        supports[int(anchor_count == 2)].append((mask.bit_count(), mask))
        while remaining:
            bit = remaining & -remaining
            remaining ^= bit
            vertex = bit.bit_length() - 1
            used = anchor_count + (vertex >= first_anchor)
            if used <= 2 and all(mask & triangle != triangle for triangle in triangles[vertex]):
                collect(remaining & ~conflicts[vertex], mask | bit, used)

    collect((1 << len(graph)) - 1, 0, 0)
    for rows in supports:
        rows.sort(reverse=True)

    def combined(first, second, banned, adjacent):
        if not first or not second:
            return -1
        best = -1
        for size, mask in first:
            if size + second[0][0] <= best:
                break
            invalid = 0
            first_mask = mask
            while mask:
                bit = mask & -mask
                invalid |= banned[bit.bit_length() - 1]
                mask ^= bit
            for other_size, other in second:
                if size + other_size <= best:
                    break
                if not invalid & other and (not adjacent or all((first_mask & other & edge) != edge for edge in edge_masks)):
                    best = size + other_size
                    break
        return best

    results = []
    for lengths in RETURN_LENGTHS:
        slots = sum(1 << (11 - r) for r in lengths)
        banned = tuple(sum(1 << j for j in range(len(graph)) if row[j] & slots) for row in paths)
        results.append(tuple(combined(supports[i], supports[j], banned, 1 in lengths) for i, j in ((0, 0), (0, 1), (1, 1))))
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
def degree_bound(ground, count, k, maximum):
    if count <= k:
        return count * maximum
    moment_budget = k * comb(ground, k)
    lo, hi = 0, count * maximum + 1
    while hi - lo > 1:
        degree, tail = divmod((lo + hi) // 2, count)
        moment = (count - tail) * comb(degree, k) + tail * comb(degree + 1, k)
        if moment <= moment_budget:
            lo = degree * count + tail
        else:
            hi = degree * count + tail
    return lo


@cache
def moment_ceiling(n, i, j, excluded):
    count = i + j
    outside = n - count
    if not count:
        return rest(n)
    applicable = (i >= 2, i > 0 and j > 0, j >= 2)

    def budget(ground, maximum):
        whole, light, marked = (count * maximum, i * maximum, j * maximum)
        for k, row in enumerate(excluded, 1):
            if row[0]:
                light = min(light, degree_bound(ground, i, k, maximum))
            if row[2]:
                marked = min(marked, degree_bound(ground, j, k, maximum))
            if all(blocked or not present for blocked, present in zip(row, applicable, strict=True)):
                whole = min(whole, degree_bound(ground, count, k, maximum))
        return min(whole, light + marked)

    degree_sum = budget(n, n - 1)
    cross = budget(outside, outside)
    internal = budget(count, count - 1) // 2
    return rest(outside) + min(degree_sum, (degree_sum + cross) // 2, cross + internal)


@cache
def levels(n, marks, low, high, caps, ceiling):
    lights = n - marks
    table = []
    for threshold in range(1, max(low, high) + 1):
        allowed = tuple(tuple(cap >= 2 * threshold for cap in row) for row in caps[:11])
        by_class = tuple(zip(*allowed, strict=True))
        combined = tuple(map(any, allowed))
        simultaneous = (caps[1], *caps[11:])
        excluded = tuple(tuple(cap < 2 * threshold for cap in row) for row in simultaneous)
        best = [0] * (ceiling + 1)
        for i, j in product(range((lights if threshold <= low else 0) + 1),
                            range((marks if threshold <= high else 0) + 1)):
            bound = min(ceiling, induced_ceiling(n, i, by_class[0]), induced_ceiling(n, j, by_class[2]),
                        moment_ceiling(n, i, j, excluded))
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
    light_ceiling = max(lights * lights // 4, EAR["short_circumference"](3, lights))
    # Reprendre le budget intérieur des classes marquée et non marquée.
    splits = MOTIF["RAW"]["core_budgets"](3, marks, lights)
    joint = max(e_mark + min(e_light, light_ceiling)
                + (min(e_cross, 4 * (n - 4)) if not mark_core and min(marks, lights) >= 4 else e_cross)
                for mark_core, _, e_mark, e_light, e_cross in splits)
    ceiling = min(rest(n), max(n * n // 4, short), joint)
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
            incidence = ear_incidence(length, a, c, left, right, edge)
            if incidence < 0:
                continue
            counts = 1 + sum(not CHORDS["pair_forbidden"](length, edge, other) for other in options)
            bound = min(base, 3 + length + incidence) + min(chords, counts) + remainder(caps)
            if bound >= floor:
                remaining.append(edge)
            else:
                best = max(best, bound)
        if len(remaining) == len(options):
            return None
        options = tuple(remaining)
    return best


@cache
def anchored_cap(length, a, c, left, right, n, marks, low, high, floor, chords, initial):
    base = 3 + length
    caps = pair_caps(length, a, c, left, right)
    best = base + len(left) + len(right) + chords + remainder_budget(n, marks, low, high, caps)
    if best >= floor:
        return None
    for x, label in product(range(1, length), range(length + 1, length + 4)):
        contact = (x, label)
        incidence = ear_incidence(length, a, c, left, right, contact=contact)
        if incidence < 0:
            continue
        limits = pair_caps(length, a, c, left, right, contact=contact)
        if limits is None:
            continue
        bound = min(initial, base + incidence) + chords + remainder_budget(n, marks, low, high, limits)
        if bound >= floor:
            return None
        best = max(best, bound)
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
                internal = ear_incidence(length, a, c, left, right)
                if internal < 0:
                    continue
                initial = min(fixed - chords, 3 + length + incidence, 3 + length + internal)
                caps = pair_caps(length, a, c, left, right)
                if caps is None:
                    continue
                other = remainder_budget(n, marks, low, high, caps)
                bound = initial + chords + other
                if bound >= floor:
                    bound = refine_chords(length, a, c, left, right, initial, chords, other,
                                          lambda bounds: remainder_budget(n, marks, low, high, bounds), floor)
                    if bound is None:
                        bound = anchored_cap(length, a, c, left, right, n, marks, low, high,
                                             floor, chords, initial)
                        if bound is None:
                            return None
                best = max(best, bound)
    return best


def verify():
    order, clique = 47, 3
    floor = 392 - comb(50 - order, 2)
    excluded, residual, coarse = [], [], []
    for length in range(11, order - clique):
        coarse_bound, rows = EAR["ear_ceiling"](order, clique, length)
        coarse.append(dict(length=length, ceiling=coarse_bound, profiles=len(rows)))
        for marks, previous in rows:
            ceiling = profile(order, length, marks, floor)
            entry = dict(length=length, marked=marks, initial_ceiling=previous)
            if ceiling is not None and ceiling < floor:
                excluded.append(dict(**entry, ceiling=ceiling))
            else:
                residual.append(entry)
    assert len(excluded) == 101, len(excluded)
    assert [(row["length"], row["marked"]) for row in residual] == [
        (11, marked) for marked in range(4, 22)
    ]
    assert max(row["ceiling"] for row in excluded) == 388
    return dict(authored_by="EPISTEME", order=order, floor=floor, clique=clique,
                coarse=coarse, excluded=excluded, residual=residual)


if __name__ == "__main__":
    print(json.dumps(verify(), ensure_ascii=False, indent=2))

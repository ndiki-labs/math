"""Rejouer les retours vers les marques et les contacts du triangle de C13 à l’ordre 47."""

from functools import cache
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
BASE = run_path(str(ROOT / "verifier-c13-ordre47-incidences-et-voisins.py"))
MOTIF, EAR, ROUTES, CHORDS, RETURN_LENGTHS = (
    BASE[key] for key in ("MOTIF", "EAR", "ROUTES", "CHORDS", "RETURN_LENGTHS")
)
rest, levels, cap_at_pivot, cap_in_bipartite_remainder, chord_options = (
    BASE[key] for key in ("rest", "levels", "cap_at_pivot", "cap_in_bipartite_remainder", "chord_options")
)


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
    if contact:
        edges.extend(contact)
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
    for position, label in contact or ():
        states[position - 1] = tuple(mask for mask in states[position - 1] if mask & (1 << (label - anchor)))
        if not states[position - 1]:
            return -1
    # La longueur de l’oreille compte les seules arêtes hors du triangle.
    bad_distances = range(9, length)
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
    returns = []
    for r in range(1, 9):
        forbidden = tuple(sum(1 << i for i in range(len(graph))
                              if any(paths[i][j] & (1 << (11 - r)) for j in (u, v)))
                          for u, v in combinations(range(first_anchor, first_anchor + 3), 2))
        returns.append(tuple(max((size for size, mask in rows if any(not mask & f for f in forbidden)), default=0)
                             for rows in supports))
    return tuple(results), tuple(returns)


@cache
def edge_splits(n, marks, ceiling):
    lights = n - marks
    light_ceiling = max(lights * lights // 4, EAR["short_circumference"](3, lights))
    raw = MOTIF["RAW"]
    best_light = {}
    for mark_core, light_core, mark_edges, light_edges, cross_edges in raw["core_budgets"](3, marks, lights):
        if not mark_core and min(marks, lights) >= 4:
            cross_edges = min(cross_edges, 4 * (n - 4))
        light_edges = min(light_edges, light_ceiling)
        for cross in range(5 * light_core, min(cross_edges, ceiling) + 1):
            marked_cap = min(mark_edges, raw["marked_column_cap"](marks, lights, 9, marks * lights - cross))
            for marked_edges in range(min(marked_cap, ceiling - cross) + 1):
                key = (marked_edges, cross)
                best_light[key] = max(best_light.get(key, 0), min(light_edges, ceiling - sum(key)))
    return tuple((mark_edges, cross, light_edges, raw["endpoint_counts"](marks, lights, mark_edges, cross, 9))
                 for (mark_edges, cross), light_edges in best_light.items())


@cache
def return_loss(n, marks, ceiling, low, high, remotes):
    if not marks:
        return (0,) * (ceiling + 1)
    loss = [low * (n - marks) + high * marks + 1] * (ceiling + 1)
    for marked_edges, cross, light_edges, endpoints in edge_splits(n, marks, ceiling):
        light_loss = ((cross + marks - 1) // marks) * max(0, low - remotes[0][0])
        mark_loss = max(count * max(0, high - remotes[r - 1][1]) for r, count in endpoints)
        credit = light_loss + mark_loss
        for edges in range(marked_edges + cross, marked_edges + cross + light_edges + 1):
            loss[edges] = min(loss[edges], credit)
    return tuple(loss)


@cache
def remainder_budget(n, marks, low, high, restrictions, mark_credits):
    caps, remotes = restrictions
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
    losses = return_loss(n, marks, ceiling, low, high, remotes) if mark_credits else (0,) * (ceiling + 1)
    total = lights * low + marks * high
    for edges in range(ceiling + 1):
        current = tuple(row[edges] for row in table)
        bound = min(sum(current), total - losses[edges])
        if edges:
            bound = min(bound, cap_at_pivot(n, edges, maximum, pair, current))
        if edges > max((n - 1) ** 2 // 4 + 1, short):
            bound = min(bound, cap_in_bipartite_remainder(n, edges, even_pair, bound))
        best = max(best, edges + bound)
    return best


def refine_chords(length, a, c, left, right, base, chords, other, remainder, floor, contacts=()):
    if a < 0 or base + 1 + other >= floor:
        return None
    best = base + 1 + other
    options = chord_options(length, a, c)
    while options:
        remaining = []
        for edge in options:
            caps = pair_caps(length, a, c, left, right, edge, contacts)
            if caps is None:
                continue
            incidence = ear_incidence(length, a, c, left, right, edge, contacts)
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
def anchored_cap(length, a, c, left, right, n, marks, low, high, floor, chords, initial, depth, mark_credits):
    base = 3 + length
    caps = pair_caps(length, a, c, left, right)
    terminals = len(left) + len(right)
    options = tuple((x, label) for x, label in product(range(1, length), range(length + 1, length + 4))
                    if ear_incidence(length, a, c, left, right, contact=((x, label),)) >= 0)

    def visit(chosen, start, limits):
        other = remainder_budget(n, marks, low, high, limits, mark_credits)
        exact = base + terminals + len(chosen) + chords + other
        if exact >= floor:
            if not mark_credits:
                return None
            exact = refine_chords(length, a, c, left, right, base + terminals + len(chosen), chords,
                                  other, lambda caps: remainder_budget(n, marks, low, high, caps, mark_credits),
                                  floor, contacts=chosen)
            if exact is None:
                return None
        best = exact
        for i in range(start, len(options)):
            extension = (*chosen, options[i])
            incidence = ear_incidence(length, a, c, left, right, contact=extension)
            if incidence < 0:
                continue
            tightened = pair_caps(length, a, c, left, right, contact=extension)
            if tightened is None:
                continue
            bound = min(initial, base + incidence) + chords + remainder_budget(n, marks, low, high, tightened, mark_credits)
            if bound >= floor:
                if len(extension) >= depth:
                    return None
                bound = visit(extension, i + 1, tightened)
                if bound is None:
                    return None
            best = max(best, bound)
        return best

    return visit((), 0, caps)


def profile(order, length, marks, floor, *, depth, mark_credits):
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
                other = remainder_budget(n, marks, low, high, caps, mark_credits)
                bound = initial + chords + other
                if bound >= floor:
                    bound = refine_chords(length, a, c, left, right, initial, chords, other,
                                          lambda bounds: remainder_budget(n, marks, low, high, bounds, mark_credits), floor)
                    if bound is None:
                        bound = anchored_cap(length, a, c, left, right, n, marks, low, high,
                                             floor, chords, initial, depth, mark_credits)
                        if bound is None:
                            return None
                best = max(best, bound)
    return best


def verify():
    order, clique = 47, 3
    floor = 392 - comb(50 - order, 2)
    coarse, earlier, corrected_residual = [], [], []
    for length in range(11, order - clique):
        coarse_bound, rows = EAR["ear_ceiling"](order, clique, length)
        coarse.append(dict(length=length, ceiling=coarse_bound, profiles=len(rows)))
        for marks, previous in rows:
            result = dict(length=length, marked=marks, initial_ceiling=previous)
            ceiling = profile(order, length, marks, floor, depth=1, mark_credits=False)
            if ceiling is not None and ceiling < floor:
                earlier.append(dict(**result, ceiling=ceiling))
            else:
                corrected_residual.append(result)

    assert len(earlier) == 99
    assert [(r["length"], r["marked"]) for r in corrected_residual] == [(11, m) for m in range(3, 23)]
    excluded, residual = [], []
    for row in corrected_residual:
        ceiling = profile(order, row["length"], row["marked"], floor, depth=2, mark_credits=True)
        if ceiling is None:
            ceiling = profile(order, row["length"], row["marked"], floor, depth=3, mark_credits=True)
        if ceiling is not None and ceiling < floor:
            excluded.append(dict(**row, ceiling=ceiling))
        else:
            residual.append(row)
    return dict(authored_by="EPISTEME", order=order, floor=floor, clique=clique,
                coarse=coarse, corrected_exclusions=earlier, added_exclusions=excluded,
                residual=residual)


if __name__ == "__main__":
    print(json.dumps(verify(), ensure_ascii=False, indent=2))

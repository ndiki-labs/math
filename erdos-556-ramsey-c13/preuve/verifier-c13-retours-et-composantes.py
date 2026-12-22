"""Rejeu du C13 sur les profils du triangle à 48 et du K5 à 49."""

from functools import cache
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
from runpy import run_path
from sys import argv

ROOT = Path(__file__).parent

def bipartite_path_cap(marks, lights, half_length):
    if marks <= half_length or lights < half_length:
        return marks * lights
    return ((half_length - 1) * marks + half_length * lights
            - half_length * (half_length - 1))


def absolute_marked_edge_cap(n, marks, caps):
    if marks < 2:
        return rest(n)
    lights = n - marks
    inside = rest(marks)
    crossing = marks * lights
    for length, row in enumerate(caps[:11], 1):
        if row[2] >= 0:
            continue
        blocks, tail = divmod(marks, length)
        inside = min(inside, blocks * comb(length, 2) + comb(tail, 2))
        if length % 2 == 0:
            crossing = min(crossing, bipartite_path_cap(marks, lights, length // 2))
    return rest(lights) + inside + crossing


@cache
def edges_after_marked_cut(n, marks, cap, threshold):
    lights = n - marks
    inside = rest(marks)
    crossing = marks * lights
    for length, allowed in enumerate(cap, 1):
        if allowed >= 2 * threshold:
            continue
        blocks, tail = divmod(marks, length)
        inside = min(inside, blocks * comb(length, 2) + comb(tail, 2))
        if length % 2 == 0:
            crossing = min(crossing, bipartite_path_cap(marks, lights, length // 2))
    return min(rest(n), rest(lights) + inside + crossing)


@cache
def removed_marks_needed(n, edges, marks, cap, threshold):
    for removed in range(marks + 1):
        order = n - removed
        if edges <= removed * order + comb(removed, 2) + edges_after_marked_cut(
                order, marks - removed, cap, threshold):
            return removed
    raise AssertionError((n, edges, marks, cap, threshold))


def cap_when_marked_returns_are_forbidden(n, edges, marks, low, high, current, limits):
    bound = sum(current)
    if marks < 2:
        return bound
    cap = tuple(row[2] for row in limits[:11])
    for threshold in range(2, high + 1):
        removed = removed_marks_needed(n, edges, marks, cap, threshold)
        if threshold == 2 and removed:
            return -1
        if not removed:
            continue
        bound = min(bound, sum(
            min(size, (n - marks if i <= low else 0) + (marks - removed if i >= threshold else marks))
            for i, size in enumerate(current, 1)
        ))
    return bound


@cache
def cap_with_rooted_components(order, roots):
    if not roots:
        return rest(order)
    return max(rest(order - covered) + 3 * (covered - 1) // 2
               for covered in range(roots, order + 1))


@cache
def cap_after_deleting(n, removed, roots):
    kept = n - removed
    lights = kept - roots
    return max(
        comb(removed, 2) + removed * min(
            lights + min(roots, max(2, root_isolates)),
            max(lights + min(1, roots), root_isolates + light_isolates + min(2, roots)),
            kept,
        ) + cap_with_rooted_components(kept - root_isolates - light_isolates, roots - root_isolates)
        for root_isolates in range(roots + 1)
        for light_isolates in range(lights + 1)
    )


@cache
def minimum_loss_from_rooted_components(n, edges, marks, maximum_roots):
    for deficit in range(maximum_roots + n - marks + 1):
        for low_removed in range(max(0, deficit - maximum_roots), min(deficit, n - marks) + 1):
            roots = maximum_roots + low_removed - deficit
            removed = marks - roots + low_removed
            if edges <= cap_after_deleting(n, removed, roots):
                return deficit
    raise AssertionError((n, edges, marks, maximum_roots))


def cap_when_high_marks_cannot_start(n, edges, marks, low, current, three):
    stable_level = max((i for i, size in enumerate(current, 1) if size == n and i <= low), default=0)
    if not stable_level or not marks:
        return sum(current)
    credits = (
        minimum_loss_from_rooted_components(n, edges, marks, maximum_roots)
        for threshold, maximum_roots in enumerate(current, 1)
        if threshold > low and maximum_roots
        and three[1] < stable_level + threshold and three[2] < 2 * threshold
    )
    return sum(current) - max(credits, default=0)


@cache
def maximum_stars_with_deleted(n, edges, removed, upper, matching):
    kept = n - removed
    for count in range(min(upper, kept), -1, -1):
        if count:
            crossing = removed * max(1, kept - count) + comb(removed, 2)
            interior = max(rest(kept - count - leaves) + leaves
                           for leaves in range(kept - count + 1))
            ceiling = crossing + interior + (count // 2 if matching else 0)
        else:
            ceiling = rest(kept) + removed * kept + comb(removed, 2)
        if edges <= ceiling:
            return count
    return -1


def cap_with_star_cuts(n, edges, marks, low, high, current, one, two):
    raw = sum(current)
    bound = raw
    classes = (n - marks, marks)
    maxima = (low, high)
    pairs = ((0, 0), (0, 1), (1, 0), (1, 1))
    for s, size in enumerate(current, 1):
        if size != n:
            break
        restrictions = {}
        for t in range(s + 1, len(current) + 1):
            starts = (classes[0] and low >= t, classes[1] and high >= t)
            if not any(starts):
                break
            if any(starts[i] and classes[j] > (i == j) and maxima[j] >= s
                   and two[i + j] >= s + t for i, j in pairs):
                continue
            matching = any(starts[i] and starts[j] and classes[j] > (i == j)
                           and one[i + j] >= 2 * t for i, j in pairs)
            restrictions[t] = matching
        if not restrictions:
            continue
        in_this_level = raw - 5
        for removed in range(min(4, n) + 1):
            tightened = list(current)
            tightened[s - 1] = n - removed
            feasible = True
            for t, matching in restrictions.items():
                cutoff = maximum_stars_with_deleted(n, edges, removed, current[t - 1], matching)
                if cutoff < 0:
                    feasible = False
                    break
                tightened[t - 1] = cutoff
            if feasible:
                in_this_level = max(in_this_level, sum(tightened))
        bound = min(bound, in_this_level)
    return bound


def add_cut_bounds_to_levels(levels):
    namespace = levels.__wrapped__.__globals__
    previous_ceiling = namespace["induced_ceiling"]

    @cache
    def refined_ceiling(n, size, paths):
        original = previous_ceiling(n, size, paths)
        outside = n - size
        internal = rest(size)
        crossing = size * outside
        for length, allowed in enumerate(paths, 1):
            if allowed:
                continue
            blocks, tail = divmod(size, length)
            internal = min(internal, blocks * comb(length, 2) + comb(tail, 2))
            if length % 2 == 0:
                crossing = min(crossing, bipartite_path_cap(size, outside, length // 2))
        return min(original, rest(outside) + internal + crossing)

    levels.cache_clear()
    namespace["induced_ceiling"] = refined_ceiling



@cache
def ear_incidence(length, a, c, left, right, extra=None, contact=None, allowed=None):
    anchor = length + 1
    edges, graph, paths = motif_paths(length, a, c, left, right, extra, contact)
    if any(paths[i][j] & (1 << 12) for i, j in edges):
        return -1
    walks = EAR["paths"](length, a, c)
    states = []
    ends = ((0, left), (length, right))
    for x in range(1, length):
        available = tuple(j for j in range(CLIQUE)
            if (allowed is None or (x, anchor + j) in allowed)
            and not paths[x][anchor + j] & (1 << 12)
            and not any(THRESHOLD <= distance < length for side in range(2) for distance in walks[x][side]
                        if any(label != j for label in ends[side][1])))
        endpoint_masks = tuple(sum(1 << label for label in labels)
                               for end, labels in ends if end in graph[x])
        masks = (sum(1 << j for j in group)
                 for size in range(CLIQUE - 1, -1, -1) for group in combinations(available, size))
        states.append(tuple(mask for mask in masks
                            if all((mask & end).bit_count() < CLIQUE - 1 for end in endpoint_masks)))
    for position, label in contact or ():
        states[position - 1] = tuple(mask for mask in states[position - 1] if mask & (1 << (label - anchor)))
        if not states[position - 1]:
            return -1
    # La longueur de l’oreille compte les seules arêtes hors du triangle.
    bad_distances = range(THRESHOLD, length)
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
                    (i + 1 in graph[j + 1] and (mask & old).bit_count() >= CLIQUE - 1)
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
def anchored_cap(length, a, c, left, right, n, marks, low, high, floor, chords, initial, depth, mark_credits):
    base = comb(CLIQUE, 2) + length
    caps = pair_caps(length, a, c, left, right)
    terminals = len(left) + len(right)
    options = tuple((x, label) for x, label in product(range(1, length), range(length + 1, length + 1 + CLIQUE))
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
            incidence = ear_incidence(length, a, c, left, right, contact=extension,
                                      allowed=frozenset((*extension, *options[i+1:])))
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





@cache
def cap_from_marked_pivot(n, marks, low, high, a, b, even, odd):
    lights = n - marks
    best = -1
    for i in range(min(marks, a) + 1):
        for j in range(max(0, a + b - lights - i), min(marks - i, b) + 1):
            sizes = (a - i, i, b - j, j)
            upper = [low, high, low, high]
            lower = (0, 2, 0, 2)
            for u in range(4):
                if not sizes[u]:
                    continue
                for v in range(4):
                    if sizes[v] <= (u == v):
                        continue
                    caps = even if u // 2 == v // 2 else odd
                    upper[u] = min(upper[u], caps[u % 2 + v % 2] - lower[v])
            if any(size and limit < least for size, limit, least in zip(sizes, upper, lower, strict=True)):
                continue
            selected = sum(size * limit for size, limit in zip(sizes, upper, strict=True))
            outside = (lights - a - b + i + j) * low + (marks - i - j) * high
            best = max(best, selected + outside)
    return best


def bound_cleaned_sides(n, marks, low, high, a, b, even, odd):
    current = BASE_CLEANED(n, marks, low, high, a, b, even, odd)
    if COMMON_NEIGHBOURS and CHECK_SQUARE and marks:
        current = min(current, cap_from_marked_pivot(n, marks, low, high, a, b, even, odd))
    return current

@cache
def cap_from_common_neighbours(n, edges, marks, low, high, even, odd):
    stops = bipartite_stops(n, edges)
    if not stops:
        return n * max(low, high)
    bounds = []
    for size, floor in stops:
        for a in range(1, size // 2 + 1):
            b = size - a
            defects = a * b - floor
            if defects < 0:
                continue
            options = set()
            for left_defects in range((b - 5) // 2 + 1):
                left = a - defects // (left_defects + 1)
                if left < 6:
                    continue
                for right_defects in range((a - 5) // 2 + 1):
                    right = b - defects // (right_defects + 1)
                    if right < 6:
                        continue
                    left_first = b - 2 * left_defects >= 6 and left - right_defects >= 2
                    right_first = a - 2 * right_defects >= 6 and right - left_defects >= 2
                    if left_first or right_first:
                        options.add((left, right))
            if not options:
                return n * max(low, high)
            bounds.append(min(bound_cleaned_sides(n, marks, low, high, left, right, even, odd)
                              for left, right in options))
    return max(bounds, default=-1)


@cache
def plain_square_possible(length, a, c, left, right, extra, contact):
    edges, graph, paths = motif_paths(length, a, c, left, right, extra, contact)
    first_anchor = length + 1
    walks = EAR["paths"](length, a, c)
    pairs = set()
    for i, j in combinations(range(len(graph)), 2):
        bad = bool(paths[i][j] & (1 << 11))
        if j < first_anchor:
            bad |= 9 <= length - (j - i) + 2 < length
        elif i < first_anchor:
            bad |= any(9 <= r + 1 < length for idx, side in enumerate((left, right))
                       for r in walks[i][idx] if any(first_anchor + k != j for k in side))
        if bad:
            pairs.add((i, j))
    supports = tuple(group for group in combinations(range(len(graph)), 3)
                     if group[1] < first_anchor and all(pair not in pairs for pair in combinations(group, 2))
                     and any(j not in graph[i] for i, j in combinations(group, 2)))
    masks = [sum(1 << i for i in group) for group in supports]

    def adjacency(forbidden_lengths):
        slots = sum(1 << length for length in forbidden_lengths)
        blocked = [sum(1 << j for j, path in enumerate(row) if path & slots) for row in paths]
        rows = []
        for group in supports:
            avoid = blocked[group[0]] | blocked[group[1]] | blocked[group[2]]
            rows.append(sum(1 << k for k, mask in enumerate(masks) if not avoid & mask))
        return rows

    same = adjacency((1, 3, 5, 7, 9))
    across = adjacency((0, 2, 4, 6, 8))
    for i, adjacent in enumerate(same):
        while adjacent:
            bit = adjacent & -adjacent
            adjacent ^= bit
            opposite = across[i] & across[bit.bit_length() - 1]
            work = opposite
            while work:
                other = work & -work
                work ^= other
                if same[other.bit_length() - 1] & opposite:
                    return True
    return False


def pair_caps(length, a, c, left, right, extra=None, contact=None):
    result = SOURCE["pair_caps"](length, a, c, left, right, extra, contact)
    if result is None:
        return None
    caps, remotes = result
    square = not CHECK_SQUARE or caps[-2][0] > 6 or caps[-1][0] > 6 or plain_square_possible(
        length, a, c, left, right, extra, contact)
    return caps, (*remotes, square)


@cache
def cap_from_four_supports(n, edges, marks, low, high):
    bounds = []
    for size, floor in bipartite_stops(n, edges):
        for a in range(1, size // 2 + 1):
            b = size - a
            defects = a * b - floor
            if defects < 0:
                continue
            per_split = []
            for selected in range(6, a + 1):
                bad = defects // (1 + (selected - 2) // 2)
                if a - bad < selected:
                    continue
                u = a - bad
                v = b - bad
                per_split.append(max(
                    marks * high + (n - marks - (u + v - i - j)) * low
                    + 3 * max(u - i, v - j) + (5 * min(u - i, v - j)) // 2
                    for i in range(marks + 1) for j in range(marks - i + 1)
                    if u + v - i - j <= n - marks
                ))
            if not per_split:
                return n * max(low, high)
            bounds.append(min(per_split))
    return max(bounds, default=n * max(low, high))

@cache
def loss_from_returns(n, marks, ceiling, low, high, remotes):
    if not marks:
        return (0,) * (ceiling + 1)
    loss = [low * (n - marks) + high * marks + 1] * (ceiling + 1)
    for inside, cross, light_edges, endpoints in SOURCE["edge_splits"](n, marks, ceiling):
        if any(count and remotes[length - 1][1] < 2 for length, count in endpoints):
            continue
        light_loss = ((cross + marks - 1) // marks) * max(0, low - remotes[0][0])
        mark_loss = max(count * max(0, high - remotes[length - 1][1]) for length, count in endpoints)
        for edges in range(inside + cross, inside + cross + light_edges + 1):
            loss[edges] = min(loss[edges], light_loss + mark_loss)
    return tuple(loss)


def core_budget(n, marks):
    lights = n - marks
    if CLIQUE == 5:
        return max(inside + outside + cross
                   for _, _, inside, outside, cross in SOURCE["PREVIOUS"]["core_caps"](5, marks, lights))
    splits = SOURCE["MOTIF"]["RAW"]["core_budgets"](3, marks, lights)
    outside_cap = max(lights * lights // 4, EAR["short_circumference"](3, lights))
    return max(inside + min(outside, outside_cap)
               + (min(cross, 4 * (n - 4)) if not marked_core and min(marks, lights) >= 4 else cross)
               for marked_core, _, inside, outside, cross in splits)


@cache
def remainder_budget(n, marks, low, high, restrictions, mark_credits):
    caps, remote_data = restrictions
    remotes, square = remote_data[:-1], remote_data[-1]
    even, odd = caps[-2:]
    caps = caps[:-2]
    short = EAR["short_circumference"](CLIQUE, n)
    ceiling = min(rest(n), max(n * n // 4, short), core_budget(n, marks),
                  absolute_marked_edge_cap(n, marks, caps))
    if ceiling < 0:
        raise AssertionError((n, marks, caps, ceiling))
    table = levels(n, marks, low, high, caps, ceiling)
    maximum = max(low if n > marks else 0, high if marks else 0)
    usable = (n - marks >= 2, 0 < marks < n, marks >= 2)
    pair = max((value for value, present in zip(caps[1], usable, strict=True) if present), default=0)
    even_pair = max((value for value, present in zip(caps[-1], usable, strict=True) if present), default=0)
    losses = loss_from_returns(n, marks, ceiling, low, high, remotes)
    total = (n - marks) * low + marks * high
    best = 0
    for edges in range(ceiling + 1):
        current = tuple(row[edges] for row in table)
        bound = min(sum(current), total - losses[edges])
        if edges:
            bound = min(bound, SOURCE["cap_at_pivot"](n, edges, maximum, pair, current))
        if edges > max((n - 1) ** 2 // 4 + 1, short):
            bound = min(bound, SOURCE["cap_in_bipartite_remainder"](n, edges, even_pair, bound))
        if edges + bound <= best:
            continue
        bound = min(
            bound,
            cap_with_prescribed_paths(n, edges, marks, low, high, even, odd),
            cap_when_marked_returns_are_forbidden(n, edges, marks, low, high, current, caps),
            cap_when_high_marks_cannot_start(n, edges, marks, low, current, caps[2]),
            cap_with_star_cuts(n, edges, marks, low, high, current, caps[0], caps[1]),
        )
        if COMMON_NEIGHBOURS and edges + bound > best:
            bound = min(bound, cap_from_common_neighbours(n, edges, marks, low, high, even, odd))
        if not square and edges + bound > best:
            bound = min(bound, cap_from_four_supports(n, edges, marks, low, high))
        best = max(best, edges + bound)
    return best


def configure(clique):
    global SOURCE, CLIQUE, THRESHOLD, EAR, rest, levels, cap_with_prescribed_paths
    global motif_paths, refine_chords, bipartite_stops, BASE_CLEANED
    CLIQUE = clique
    THRESHOLD = 12 - clique
    name = ("verifier-c13-ordre47-retours-et-colonnes.py" if clique == 3
            else "verifier-c13-petites-cliques-contacts-et-cordes.py")
    SOURCE = run_path(str(ROOT / name))
    profile = SOURCE["profile"]
    env = profile.__globals__
    if clique == 5:
        env.update(CLIQUE=5, CLIQUE_EDGES=10, THRESHOLD=7, CORE_DEGREE=4)
    env["RETURN_LENGTHS"] = (*SOURCE["RETURN_LENGTHS"], (2, 4, 6, 8, 10), (3, 5, 7, 9, 11))
    EAR, rest, levels = (SOURCE[name] for name in ("EAR", "rest", "levels"))
    motif_paths, refine_chords = (SOURCE[name] for name in ("motif_paths", "refine_chords"))
    globals()["chord_options"] = SOURCE["chord_options"]
    cleaned = run_path(str(ROOT / "verifier-c13-ordres48-49-budgets.py"))
    cap_with_prescribed_paths = cleaned["cap_with_prescribed_paths"]
    bipartite_stops = cleaned["bipartite_stops"]
    BASE_CLEANED = cleaned["bound_cleaned_sides"]
    cap_with_prescribed_paths.__wrapped__.__globals__.update(
        CLIQUE=clique, EAR=EAR, rest=rest, bound_cleaned_sides=bound_cleaned_sides
    )
    add_cut_bounds_to_levels(levels)
    env.update(ear_incidence=ear_incidence, remainder_budget=remainder_budget, anchored_cap=anchored_cap, pair_caps=pair_caps)
    return profile


CHECK_SQUARE = COMMON_NEIGHBOURS = False


def profile_limit(profile, order, length, marks, floor, clique):
    global CHECK_SQUARE, COMMON_NEIGHBOURS
    depth = 3 if clique == 3 else 4
    options = ((False, False), (True, marks <= 1)) if clique == 3 else ((False, False),)
    for common_neighbours, square in options:
        if (COMMON_NEIGHBOURS, CHECK_SQUARE) != (common_neighbours, square):
            COMMON_NEIGHBOURS, CHECK_SQUARE = common_neighbours, square
            remainder_budget.cache_clear()
            anchored_cap.cache_clear()
            cap_with_prescribed_paths.cache_clear()
        ceiling = profile(order, length, marks, floor, depth=depth, mark_credits=True)
        if ceiling is not None:
            return ceiling
    return None


def verify(order, clique, lengths=()):
    data = json.loads((ROOT / "certificat-c13-ordres48-49-budgets.json").read_bytes())
    start = next(row for row in data["cliques"] if (row["order"], row["clique"]) == (order, clique))
    profile = configure(clique)
    excluded, residual = [], []
    for entry in start["residual"]:
        length, marks = entry["length"], entry["marked"]
        if lengths and length not in lengths:
            continue
        ceiling = profile_limit(profile, order, length, marks, start["floor"], clique)
        if ceiling is None:
            residual.append(entry)
        else:
            assert ceiling < start["floor"]
            excluded.append(dict(**entry, ceiling=ceiling))
    return dict(authored_by="EPISTEME", order=order, clique=clique, floor=start["floor"],
                excluded=excluded, residual=residual)


if __name__ == "__main__":
    counts = {(48, 3), (49, 5)}
    if len(argv) < 3 or tuple(map(int, argv[1:3])) not in counts:
        raise SystemExit("Usage : verifier-c13-retours-et-composantes.py 48 3 | 49 5 [longueurs]")
    order, clique = map(int, argv[1:3])
    print(json.dumps(verify(order, clique, tuple(map(int, argv[3:]))), ensure_ascii=False, indent=2))

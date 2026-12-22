"""Réutiliser les plafonds de retours à l’ordre 49 pour K3 et K4."""

from functools import cache
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path
from sys import argv

ROOT = Path(__file__).parent
BASE = run_path(str(ROOT / "verifier-c13-retours-et-composantes.py"))
ENGINE = BASE["configure"].__globals__
original_pair_caps = BASE["pair_caps"]
original_core_budget = BASE["core_budget"]
original_common_neighbours = BASE["cap_from_common_neighbours"]
original_remainder = BASE["remainder_budget"]
active_mark = ()


@cache
def support_catalog(length, a, c, left, right, extra, contact):
    _, graph, paths = ENGINE["motif_paths"](length, a, c, left, right, extra, contact)
    first_anchor = length + 1
    walks = ENGINE["EAR"]["paths"](length, a, c)
    threshold = ENGINE["THRESHOLD"]
    clique = ENGINE["CLIQUE"]
    conflicts = [0] * len(graph)
    for i, j in combinations(range(len(graph)), 2):
        forbidden = bool(paths[i][j] & (1 << 11))
        if j < first_anchor:
            forbidden |= threshold <= length - (j - i) + 2 < length
        elif i < first_anchor:
            forbidden |= any(threshold <= r + 1 < length for idx, side in enumerate((left, right))
                             for r in walks[i][idx] if any(first_anchor + k != j for k in side))
        if forbidden:
            conflicts[i] |= 1 << j
            conflicts[j] |= 1 << i

    clique_masks = tuple(sum(1 << i for i in group)
                         for group in combinations(range(len(graph)), clique)
                         if all(j in graph[i] for i, j in combinations(group, 2)))

    def blocked_for(lengths):
        slots = sum(1 << i for i in lengths)
        return tuple(sum(1 << j for j, bits in enumerate(row) if bits & slots) for row in paths)

    same_bad = blocked_for((1, 3, 5, 7, 9))
    opposite_bad = blocked_for((0, 2, 4, 6, 8))
    plain, marked = [], []

    def collect(remaining, mask, anchors, same, opposite):
        rows = marked if anchors >= 2 else plain
        rows.append((mask.bit_count(), mask, same, opposite))
        while remaining:
            bit = remaining & -remaining
            remaining ^= bit
            i = bit.bit_length() - 1
            count = anchors + (i >= first_anchor)
            extension = mask | bit
            if count < clique and all(extension & old != old for old in clique_masks):
                collect(remaining & ~conflicts[i], extension, count, same | same_bad[i],
                        opposite | opposite_bad[i])

    collect((1 << len(graph)) - 1, 0, 0, 0, 0)
    return sorted(plain, reverse=True), marked


@cache
def square_possible(length, a, c, left, right, extra, contact):
    plain, _ = support_catalog(length, a, c, left, right, extra, contact)
    triples = [(mask, same, opposite) for size, mask, same, opposite in plain if size == 3]
    for mask, forbidden, cross in triples:
        for other, _, second_cross in triples:
            if forbidden & other:
                continue
            opposite = [(candidate, same) for candidate, same, _ in triples
                        if not (cross | second_cross) & candidate]
            if any(not first_bad & second for _, first_bad in opposite for second, _ in opposite):
                return True
    return False


def maximum_pair(rows, columns, blocking_index):
    best = 0
    for row in rows:
        weight, _, _, _ = row
        if weight + columns[0][0] <= best:
            break
        blocked = row[blocking_index]
        for total, mask, _, _ in columns:
            if weight + total <= best:
                break
            if not blocked & mask:
                best = weight + total
                break
    return best


@cache
def fixed_mark_capacities(length, a, c, left, right, extra, contact):
    plain, marked = support_catalog(length, a, c, left, right, extra, contact)
    capacities = set()
    for size, _, same, opposite in marked:
        near = tuple(row for row in plain if not row[1] & same)
        far = tuple(row for row in plain if not row[1] & opposite)
        capacities.add((size, near[0][0], far[0][0], maximum_pair(near, near, 2),
                        maximum_pair(far, far, 2), maximum_pair(near, far, 3)))
    return tuple(sorted(capacities))


def pair_caps(length, a, c, left, right, extra=None, contact=None):
    result = original_pair_caps(length, a, c, left, right, extra, contact)
    if result is None or ENGINE["CLIQUE"] != 4 or not ENGINE["CHECK_SQUARE"]:
        return result
    caps, remotes = result
    fixed = fixed_mark_capacities(length, a, c, left, right, extra, contact)
    return caps, (*remotes[:-1], fixed, remotes[-1])


def plain_square_possible(length, a, c, left, right, extra, contact):
    if ENGINE["CLIQUE"] == 4:
        return square_possible(length, a, c, left, right, extra, contact)
    return BASE["plain_square_possible"](length, a, c, left, right, extra, contact)


@cache
def fixed_mark_cut(n, low, high, a, b, even, odd, capacities):
    # Si la marque est hors de la coupe, les deux parts n’ont que des sommets simples.
    best = ENGINE["BASE_CLEANED"](n - 1, 0, low, high, a, b, even, odd) + high if a + b < n else -1
    for size, near, far, pair_near, pair_far, cross in capacities:
        for x, y in ((a - 1, b), (b - 1, a)):
            x_cap = x * min(near, low)
            y_cap = y * min(far, low)
            if x >= 2:
                x_cap = min(x_cap, x * pair_near // 2)
            if y >= 2:
                y_cap = min(y_cap, y * pair_far // 2)
            if x and y:
                if x >= y:
                    total = min(x_cap + y_cap, y * cross + (x - y) * x_cap // x)
                else:
                    total = min(x_cap + y_cap, x * cross + (y - x) * y_cap // y)
            else:
                total = x_cap + y_cap
            best = max(best, min(size, high) + total + (n - a - b) * low)
    return best


def bound_cleaned_sides(n, marks, low, high, a, b, even, odd):
    original = BASE["bound_cleaned_sides"](n, marks, low, high, a, b, even, odd)
    if marks == 1 and active_mark:
        return min(original, fixed_mark_cut(n, low, high, a, b, even, odd, active_mark))
    return original


@cache
def common_neighbours_with_mark(n, edges, marks, low, high, even, odd, fixed):
    global active_mark
    active_mark = fixed
    try:
        # La capacité dépend aussi du support de la marque, absent de la clé d’origine.
        return original_common_neighbours.__wrapped__(n, edges, marks, low, high, even, odd)
    finally:
        active_mark = ()


def common_neighbours(n, edges, marks, low, high, even, odd):
    if current_capacities:
        return common_neighbours_with_mark(n, edges, marks, low, high, even, odd, current_capacities)
    return original_common_neighbours(n, edges, marks, low, high, even, odd)


current_capacities = ()


@cache
def remainder_budget(n, marks, low, high, restrictions, mark_credits):
    global current_capacities
    has_fixed = ENGINE["CLIQUE"] == 4 and ENGINE["CHECK_SQUARE"]
    if has_fixed:
        current_capacities = restrictions[1][-2]
    try:
        # La clé de ce cache inclut les capacités du support fixé.
        return original_remainder.__wrapped__(n, marks, low, high, restrictions, mark_credits)
    finally:
        current_capacities = ()


def core_budget(n, marks):
    if ENGINE["CLIQUE"] == 4:
        return max(inside + outside + cross for _, _, inside, outside, cross
                   in ENGINE["SOURCE"]["PREVIOUS"]["core_caps"](4, marks, n - marks))
    return original_core_budget(n, marks)


def profile_limit(profile, order, length, marks, floor, clique):
    if clique == 3:
        return BASE["profile_limit"](profile, order, length, marks, floor, clique)
    for common, square in ((False, False), (True, marks <= 1)):
        ENGINE.update(COMMON_NEIGHBOURS=common, CHECK_SQUARE=square)
        remainder_budget.cache_clear()
        ENGINE["anchored_cap"].cache_clear()
        ENGINE["cap_with_prescribed_paths"].cache_clear()
        ceiling = profile(order, length, marks, floor, depth=4, mark_credits=True)
        if ceiling is not None:
            return ceiling
    return None


if __name__ == "__main__":
    if len(argv) < 2 or argv[1] not in ("3", "4"):
        raise SystemExit("Usage : verifier-c13-ordre49-marque-fixee.py 3|4 [longueurs]")
    clique = int(argv[1])
    if clique == 4:
        ENGINE.update(pair_caps=pair_caps, plain_square_possible=plain_square_possible,
                      bound_cleaned_sides=bound_cleaned_sides, cap_from_common_neighbours=common_neighbours,
                      remainder_budget=remainder_budget, core_budget=core_budget, profile_limit=profile_limit)
    print(json.dumps(BASE["verify"](49, clique, tuple(map(int, argv[2:]))),
                     ensure_ascii=False, indent=2))

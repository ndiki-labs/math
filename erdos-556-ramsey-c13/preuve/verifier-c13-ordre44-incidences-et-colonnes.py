"""Rejouer les incidences et les retours des petites cliques de C13 à l’ordre 44."""

from functools import cache
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
PREVIOUS = run_path(str(ROOT / "verifier-c13-petites-cliques-retours-couples.py"))
V, rest, attach, path_cap = (PREVIOUS[name] for name in ("V", "rest", "attach", "path_cap"))
core_budgets = PREVIOUS["core_budgets"]
endpoint_counts = PREVIOUS["endpoint_counts"]
light_core_degree = PREVIOUS["light_core_degree"]
check_five_attachments = PREVIOUS["check_five_attachments"]


@cache
def ear_positions(threshold, count):
    return tuple(points for points in combinations(range(12), count)
                 if all(not 3 <= j - i <= 13 - threshold for i, j in combinations(points, 2)))


def supports(clique, walks, ends):
    threshold = 12 - clique
    unrestricted = [(points, None) for points in ear_positions(threshold, 5)]
    anchored = []
    for points, anchor in product(ear_positions(threshold, 4), range(clique)):
        if all(not threshold <= distance + 1 < 11
               for point in points for side in range(2) for distance in walks[point][side]
               if any(anchor != end for end in ends[side])):
            anchored.append((points, anchor))
    return unrestricted + anchored


def avoids_return(first, second, clique, walks, ends):
    left, left_anchor = first
    right, right_anchor = second
    forbidden = {9, *range(5, clique + 4)}
    if any(abs(i - j) in forbidden for i, j in product(left, right)):
        return False
    for anchor, points in ((left_anchor, right), (right_anchor, left)):
        if anchor is None:
            continue
        for point, side in product(points, range(2)):
            for end in ends[side]:
                steps = (0,) if anchor == end else range(1, clique)
                if any(distance + step + 1 == 9
                       for distance, step in product(walks[point][side], steps)):
                    return False
    return True


def check_five_total_attachments(clique):
    ends_options = [((0,), (1,)), ((0, 1), (2,)), ((0,), (1, 2))]
    if clique >= 4:
        ends_options.append(((0, 1), (2, 3)))
    for chord_skip in range(-1, 11 - clique):
        shapes = [(-1, -1)] if chord_skip < 0 else [(i, chord_skip - i) for i in range(chord_skip + 1)]
        for (left, right), ends in product(shapes, ends_options):
            walks = V["paths"](11, left, right)
            possibilities = supports(clique, walks, ends)
            assert not any(avoids_return(a, b, clique, walks, ends)
                           for a, b in product(possibilities, repeat=2))


@cache
def marked_column_cap(marked, light, threshold, defects):
    ceiling = comb(marked, 2)
    degree = (threshold + 1) // 2
    for columns in range(1, min(degree - 1, light) + 1):
        selected_defects = columns * defects // light
        length = threshold - 2 * columns
        if marked - selected_defects < columns + length + 1:
            continue
        unanchored = selected_defects // columns
        if length == 1:
            limit = comb(unanchored, 2)
        elif length == 2:
            limit = max(comb(unanchored, 2), unanchored) + (marked - unanchored) // 2
        else:
            limit = (path_cap(marked - unanchored, length)
                     + unanchored * (marked - unanchored) + comb(unanchored, 2))
        ceiling = min(ceiling, limit)
    return ceiling


@cache
def short_returns_bound(clique, p, a, c, marked, light, left_multiple, right_multiple, required):
    threshold = 12 - clique
    degree = (threshold + 1) // 2
    size = marked + light
    mark_base = attach(p, threshold, a, c, (0,))

    def plain(returns):
        return V["plain_incidence"](p, threshold, a, c, returns, left_multiple, right_multiple)

    plain_base = plain(())
    base = marked * (mark_base + clique - 1) + light * plain_base
    # Paths from the d-core give these credits even when the edge budget is small.
    core_mark_gain = mark_base - attach(p, threshold, a, c, tuple(range(0, 2 * degree, 2)))
    core_plain_gain = plain_base - plain(tuple(range(1, 2 * degree, 2)))
    mark_gain = {q: mark_base - attach(p, threshold, a, c, (0, q)) for q in range(1, threshold)}
    plain_gain = {q: plain_base - plain((q,)) for q in (1, 2, 3, 4)}
    profile_cap = rest(clique, size)
    low_incidence = 4 if p == 11 else 5
    high_limit = {
        edges: max(h for h in range(light + 1) if edges <= rest(clique, size - h) + size)
        for edges in range(profile_cap + 1)
    } if p in (11, 12) and plain_base > low_incidence else {}
    for core_marks, core_light, max_mark, max_plain, max_cut in core_budgets(clique, marked, light):
        for edges_mark in range(max_mark + 1):
            for cut in range(degree * core_light, min(max_cut, profile_cap - edges_mark) + 1):
                defects = marked * light - cut
                if edges_mark > marked_column_cap(marked, light, threshold, defects):
                    continue
                if threshold % 2 == 0 and light >= degree:
                    if marked - degree * defects // light >= degree + 1:
                        continue
                complete = threshold % 2 == 1 and marked - defects >= degree + 1
                plain_limit = 0 if complete and light >= degree else max_plain
                if light == threshold - 1 and cut > max(marked, light):
                    plain_limit = min(plain_limit, comb(light, 2) - light + 3)
                upper = min(plain_limit, profile_cap - edges_mark - cut)
                below = max(0, required - base - edges_mark - cut)
                if below > upper:
                    continue
                mark_credit = max(core_marks * core_mark_gain, max(
                    count * mark_gain[length]
                    for length, count in endpoint_counts(marked, light, edges_mark, cut, threshold)))
                first_credit = ((cut + marked - 1) // marked) * plain_gain[1] if marked else 0
                fixed = max(first_credit, core_light * core_plain_gain)
                for edges_plain in range(below, upper + 1):
                    edges = edges_mark + cut + edges_plain
                    minimum = light_core_degree(clique, marked, light, edges_plain, cut)
                    plain_credit = max(fixed, max(max(0, minimum - q + 2) * plain_gain[q] for q in (2, 3, 4)))
                    if high_limit:
                        plain_credit = max(plain_credit, (light - high_limit[edges]) * (plain_base - low_incidence))
                    if edges + base - mark_credit - plain_credit < required:
                        continue
                    choices = V["good_options"](clique, size, edges)
                    if choices:
                        worst = max(min(min(3 * good + 6, 6 * good) + max(clique - 1, large)
                                        + max(k * (mark_base + clique - 1) + (size - good - k) * plain_base
                                              for k in range(max(0, marked - good), min(marked, size - good) + 1))
                                        for good, large, _ in split) for split in choices)
                        if edges + worst < required:
                            continue
                    return False
    return True


def verify_clique(clique, order):
    threshold = 12 - clique
    check_five_attachments(12, threshold)
    check_five_total_attachments(clique)
    floor = 392 - comb(50 - order, 2)
    excluded, residual = [], []
    for p in range(11, order - clique):
        _, cases = V["ear_ceiling"](order, clique, p)
        size = order - clique - p - 1
        for marked, _ in cases:
            for t in range(-1, 11 - clique):
                shapes = [(-1, -1)] if t < 0 else [(a, t - a) for a in range(t + 1)]
                for (a, c), (left, right) in product(shapes, product((False, True), repeat=2)):
                    base = comb(clique, 2) + p + V["chords"](p, threshold, t)
                    base += V["clique_incidence"](clique, p, a, c, left, right)
                    if base + V["remainder_ceiling"](clique, p, a, c, size, marked, left, right) < floor:
                        continue
                    if not short_returns_bound(clique, p, a, c, marked, size - marked, left, right, floor - base):
                        residual.append([p, marked])
                        break
                else:
                    continue
                break
            else:
                excluded.append([p, marked])
    return dict(clique=clique, order=order, floor=floor, excluded_profiles=len(excluded), excluded=excluded, residual=residual)


if __name__ == "__main__":
    for clique in (3, 4, 5):
        print(json.dumps(verify_clique(clique, 44)), flush=True)

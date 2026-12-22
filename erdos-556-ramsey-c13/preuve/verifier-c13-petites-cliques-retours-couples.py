"""Check the joint return and attachment budgets for C13 at orders 42 and 43."""

from functools import cache
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
V = run_path(str(ROOT / "verifier-c13-petites-cliques-attaches-et-coeur.py"))
RETURNS = run_path(str(ROOT / "verifier-c13-clique6-retours-reste.py"))
rest, attach, path_cap = (V[name] for name in ("rest", "attach", "path_cap"))


def turan(clique, order):
    part, remainder = divmod(order, clique)
    return comb(order, 2) - clique * comb(part, 2) - remainder * part


@cache
def marked_path_cap(clique, order, threshold):
    if order < 2:
        return 0
    bounds = []
    for size in range(1, order + 1):
        ceiling = turan(clique, size)
        if size > threshold:
            circumference_target = threshold + 2
            kopylov = max(comb(circumference_target - t, 2)
                          + t * (size + 1 - circumference_target + t)
                          for t in (2, (threshold + 1) // 2)) - size
            ceiling = min(ceiling, kopylov)
        bounds.append(ceiling + marked_path_cap(clique, order - size, threshold))
    return min(path_cap(order, threshold), max(bounds))


def check_five_attachments(length, threshold):
    windows = set()
    for first, second in combinations(range(length + 1), 2):
        for left, right in product((1, 2), repeat=2):
            if second + right > length or second - first - left < length + 3 - threshold:
                continue
            positions = [*range(first, first + left + 1), *range(second, second + right + 1)]
            windows.update(combinations(positions, 5))
    assert windows
    forbidden = {9, *range(5, length + 5 - threshold)}
    assert all(any(abs(i - j) in forbidden for i in a for j in b)
               for a, b in product(windows, repeat=2))


@cache
def endpoint_counts(marked, light, edges, cut, threshold):
    counts = []
    for length in range(1, threshold):
        if length == 1:
            count = next(k for k in range(marked + 1) if comb(k, 2) >= edges)
        elif length == 2:
            count = RETURNS["two_edge_endpoints"](marked, edges, light, cut)
        elif length == 4:
            count = RETURNS["four_edge_endpoints"](marked, light, edges, cut)
        else:
            count = next(k for k in range(marked + 1)
                         if k != 1 and edges <= path_cap(marked - k, length)
                         + k * (marked - k) + comb(k, 2))
        counts.append((length, count))
    return tuple(counts)


@cache
def light_core_degree(clique, marked, light, edges, cut):
    certified = 0
    for degree in range(2, light):
        if edges <= (degree - 1) * light - comb(degree, 2):
            continue
        sizes = [size for size in range(degree + 1, light + 1)
                 if edges <= (degree - 1) * (light - size) + rest(clique, size)]
        if sizes and cut > marked * (light - min(sizes)):
            certified = degree
    return certified


@cache
def core_budgets(clique, marked, light):
    threshold = 12 - clique
    degree = (threshold + 1) // 2
    mark_cap, light_cap = marked_path_cap(clique, marked, threshold), rest(clique, light)
    cases = [(0, 0, mark_cap, light_cap, min(marked * light, (degree - 1) * (marked + light)))]
    for count in range(1, min(marked, light) // degree + 1):
        core_marks = degree * count
        mark_limit = mark_cap
        if threshold % 2:
            mark_limit = min(mark_limit, count * turan(clique, degree)
                             + marked_path_cap(clique, marked - core_marks, threshold))
        for core_light in range(core_marks, light + 1):
            lo = (core_light + count - 1) // count
            hi = core_light - degree * (count - 1)
            plain_limit = min(light_cap, max(
                (comb(size, 2) if size == degree else size // 2)
                + (light - size) + rest(clique, light - size)
                for size in range(lo, hi + 1)))
            cut_limit = min(marked * light, (degree - 1) * (marked + light)
                            + core_light - (degree - 1) * core_marks)
            cases.append((core_marks, core_light, mark_limit, plain_limit, cut_limit))
    return tuple(cases)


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
    high_limit = {
        edges: max(h for h in range(light + 1) if edges <= rest(clique, size - h) + size)
        for edges in range(profile_cap + 1)
    } if p in (11, 12) and plain_base > 5 else {}
    for core_marks, core_light, max_mark, max_plain, max_cut in core_budgets(clique, marked, light):
        for edges_mark in range(max_mark + 1):
            for cut in range(degree * core_light, min(max_cut, profile_cap - edges_mark) + 1):
                defects = marked * light - cut
                complete = bool(threshold % 2 and light >= degree - 1 and marked - defects >= degree + 1)
                if complete and edges_mark > comb(defects // light, 2):
                    continue
                if not threshold % 2 and light >= degree and marked - defects >= degree + 1:
                    continue
                if not threshold % 2 and light >= degree - 1 and marked - defects >= degree + 2:
                    unanchored = defects // light
                    if edges_mark > max(comb(unanchored, 2), unanchored) + (marked - unanchored) // 2:
                        continue
                plain_limit = 0 if complete and light >= degree else max_plain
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
                        plain_credit = max(plain_credit, (light - high_limit[edges]) * (plain_base - 5))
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
    for length in (11, 12):
        check_five_attachments(length, threshold)
    floor = 392 - comb(50 - order, 2)
    excluded, residual = 0, []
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
                excluded += 1
    return dict(clique=clique, order=order, floor=floor, excluded_profiles=excluded, residual=residual)


if __name__ == "__main__":
    result = [verify_clique(clique, order) for order in (42, 43) for clique in (3, 4, 5)]
    assert all(not row["residual"] for row in result[:-1])
    assert result[-1]["residual"] == [[11, 20], [11, 21]]
    print(json.dumps(dict(authored_by="EPISTEME", results=result), indent=2))

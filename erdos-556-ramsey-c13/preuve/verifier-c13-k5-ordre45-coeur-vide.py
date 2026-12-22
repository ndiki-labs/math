"""Rejouer les huit profils du K5 de C13 à l’ordre 45."""

from functools import cache
from itertools import product
import json
from math import comb
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
PREVIOUS = run_path(str(ROOT / "verifier-c13-ordre45-ancrages-communs.py"))
V, rest, attach = (PREVIOUS[name] for name in ("V", "rest", "attach"))
marked_column_cap = PREVIOUS["marked_column_cap"]
core_budgets = PREVIOUS["core_budgets"]
endpoint_counts = PREVIOUS["endpoint_counts"]
light_core_degree = PREVIOUS["light_core_degree"]


def empty_core_cap(order):
    if order <= 6:
        return order * order // 4
    return 3 * (order - 6) + 9


@cache
def excludes_profile(a, c, marked, left_multiple, right_multiple, required):
    clique, p = 5, 11
    light = 28 - marked
    threshold = 12 - clique
    degree = (threshold + 1) // 2
    size = marked + light
    mark_base = attach(p, threshold, a, c, (0,))

    def plain(returns):
        return V["plain_incidence"](p, threshold, a, c, returns, left_multiple, right_multiple)

    plain_base = plain(())
    anchor_ceiling = V["clique_incidence"](clique, p, a, c, left_multiple, right_multiple)
    base = marked * (mark_base + clique - 1) + light * plain_base
    signatures = PREVIOUS["anchor_budgets"](clique, p, a, c, left_multiple, right_multiple)
    if not signatures:
        return True
    # Les retours fournis par le d-cœur donnent un crédit indépendant du budget.
    core_mark_gain = mark_base - attach(p, threshold, a, c, tuple(range(0, 2 * degree, 2)))
    core_plain_gain = plain_base - plain(tuple(range(1, 2 * degree, 2)))
    mark_gain = {q: mark_base - attach(p, threshold, a, c, (0, q)) for q in range(1, threshold)}
    plain_gain = {q: plain_base - plain((q,)) for q in (1, 2, 3, 4)}
    profile_cap = rest(clique, size)
    low_incidence = 4
    high_limit = {
        edges: max(h for h in range(light + 1) if edges <= rest(clique, size - h) + size)
        for edges in range(profile_cap + 1)
    } if plain_base > low_incidence else {}
    for core_marks, core_light, max_mark, max_plain, max_cut in core_budgets(clique, marked, light):
        if core_marks == 0:
            max_cut = min(max_cut, empty_core_cap(size))
        for edges_mark in range(max_mark + 1):
            for cut in range(degree * core_light, min(max_cut, profile_cap - edges_mark) + 1):
                defects = marked * light - cut
                if edges_mark > marked_column_cap(marked, light, threshold, defects):
                    continue
                complete = marked - defects >= degree + 1
                plain_limit = 0 if complete and light >= degree else max_plain
                if light == threshold - 1 and cut > max(marked, light):
                    plain_limit = min(plain_limit, comb(light, 2) - light + 3)
                upper = min(plain_limit, profile_cap - edges_mark - cut)
                below = max(0, required - base - edges_mark - cut)
                if below > upper:
                    continue
                counts = endpoint_counts(marked, light, edges_mark, cut, threshold)
                mark_credit = max(core_marks * core_mark_gain, max(
                    count * mark_gain[length] for length, count in counts))
                coupled_cap = max(
                    row[0] + marked * row[1] - max(
                        count * (row[1] - row[length + 1]) for length, count in counts)
                    for row in signatures
                )
                mark_credit = max(mark_credit, anchor_ceiling + marked * mark_base - coupled_cap)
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



def verify():
    assert empty_core_cap(28) == 75
    floor = 392 - comb(50 - 45, 2)
    results = []
    for marked in range(16, 24):
        checked = 0
        for skip in range(-1, 6):
            shapes = [(-1, -1)] if skip < 0 else [(i, skip - i) for i in range(skip + 1)]
            for (a, c), (left, right) in product(shapes, product((False, True), repeat=2)):
                fixed = comb(5, 2) + 11 + V["chords"](11, 7, skip)
                fixed += V["clique_incidence"](5, 11, a, c, left, right)
                if fixed + V["remainder_ceiling"](5, 11, a, c, 28, marked, left, right) < floor:
                    continue
                assert excludes_profile(a, c, marked, left, right, floor - fixed), (marked, a, c, left, right)
                checked += 1
        results.append(dict(marked=marked, ceiling=floor - 1, shape_checks=checked))
    return dict(authored_by="EPISTEME", order=45, clique=5, ear_length=11, floor=floor,
                empty_core_old_cap=84, empty_core_cap=75, results=results)


if __name__ == "__main__":
    print(json.dumps(verify(), ensure_ascii=False, indent=2))

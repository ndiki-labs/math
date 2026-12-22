"""Adapter le budget commun des ancres à l’ordre 45 de C13."""

from functools import cache
from itertools import product
import json
from math import comb
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
PREVIOUS = run_path(str(ROOT / "verifier-c13-ordre44-incidences-et-colonnes.py"))
V, rest, attach = (PREVIOUS[name] for name in ("V", "rest", "attach"))
marked_column_cap = PREVIOUS["marked_column_cap"]
core_budgets = PREVIOUS["core_budgets"]
endpoint_counts = PREVIOUS["endpoint_counts"]
light_core_degree = PREVIOUS["light_core_degree"]


@cache
def anchor_budgets(clique, p, a, c, left_multiple, right_multiple):
    threshold = 12 - clique
    caps = [clique - 1 if left_multiple else 1]
    for left, right in V["paths"](p, a, c)[1:-1]:
        blocked_left = any(threshold <= d < p for d in left)
        blocked_right = any(threshold <= d < p for d in right)
        if (blocked_left and (blocked_right or left_multiple)) or (blocked_right and right_multiple):
            caps.append(0)
        else:
            caps.append(1 if blocked_left or blocked_right else clique - 1)
    caps.append(clique - 1 if right_multiple else 1)
    positions = [i for i in range(1, p) if caps[i]]
    distances = [[set() for _ in range(p + 1)] for _ in range(p + 1)]
    for i, j in product(range(p + 1), repeat=2):
        distances[i][j].add(abs(i - j))
        # Le segment peut être vide si l’attache arrive à la position de l’ancre.
        if a >= 0:
            for start, end in ((a, p - c), (p - c, a)):
                if not (V["interval"](i, start) & V["interval"](j, end)):
                    distances[i][j].add(abs(i - start) + 1 + abs(j - end))
    conflicts = [
        sum(1 << j for j in range(p + 1) if any(threshold <= d < p for d in distances[i][j]))
        for i in range(p + 1)
    ]
    no_anchor = [
        [
            sum(1 << i for i in range(p + 1) if any(threshold <= d + 1 + q < p for d in distances[i][j]))
            for j in range(p + 1)
        ]
        for q in range(threshold)
    ]
    incompatible_pairs = [
        sum(1 << j for j in range(p + 1) if 3 <= abs(i - j) <= p + 2 - threshold)
        for i in range(p + 1)
    ]

    @cache
    def independent_size(mask):
        if not mask:
            return 0
        bit = mask & -mask
        vertex = bit.bit_length() - 1
        without_vertex = independent_size(mask ^ bit)
        with_vertex = 1 + independent_size(mask & ~(bit | incompatible_pairs[vertex]))
        return max(without_vertex, with_vertex)

    original = V["clique_incidence"](clique, p, a, c, left_multiple, right_multiple)
    options = set()
    for bits in range(1 << len(positions)):
        included = [0, p] + [pos for k, pos in enumerate(positions) if bits >> k & 1]
        mask = sum(1 << pos for pos in included)
        if (left_multiple and conflicts[0] & mask) or (right_multiple and conflicts[p] & mask):
            continue
        cap = sum(1 if conflicts[pos] & mask else caps[pos] for pos in included)
        free = (1 << (p + 1)) - 1
        for pos in included:
            free &= ~no_anchor[0][pos]
        attachment_caps = []
        for q in range(threshold):
            allowed = free
            for pos in included:
                allowed &= ~no_anchor[q][pos]
            attachment_caps.append(independent_size(allowed))
        options.add((min(original, cap), *attachment_caps))
    signatures = sorted(options, reverse=True)
    return tuple(
        row for index, row in enumerate(signatures)
        if not any(all(x >= y for x, y in zip(other, row, strict=True)) for other in signatures[:index])
    )


@cache
def excludes_profile(clique, p, a, c, marked, light, left_multiple, right_multiple, required):
    threshold = 12 - clique
    degree = (threshold + 1) // 2
    size = marked + light
    mark_base = attach(p, threshold, a, c, (0,))

    def plain(returns):
        return V["plain_incidence"](p, threshold, a, c, returns, left_multiple, right_multiple)

    plain_base = plain(())
    anchor_ceiling = V["clique_incidence"](clique, p, a, c, left_multiple, right_multiple)
    base = marked * (mark_base + clique - 1) + light * plain_base
    signatures = anchor_budgets(clique, p, a, c, left_multiple, right_multiple)
    if not signatures:
        return True
    # Les retours fournis par le d-cœur donnent un crédit indépendant du budget.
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




ORDER = 45
FLOOR = 392 - comb(50 - ORDER, 2)


def verify_clique(clique, candidates):
    closed, residual = [], []
    for p, marked in candidates:
        size = ORDER - clique - p - 1
        found = False
        for skip in range(-1, 11 - clique):
            shapes = [(-1, -1)] if skip < 0 else [(i, skip - i) for i in range(skip + 1)]
            for (left_skip, right_skip), (left_multiple, right_multiple) in product(
                shapes, product((False, True), repeat=2)
            ):
                fixed = comb(clique, 2) + p + V["chords"](p, 12 - clique, skip)
                fixed += V["clique_incidence"](clique, p, left_skip, right_skip, left_multiple, right_multiple)
                preliminary = V["remainder_ceiling"](
                    clique, p, left_skip, right_skip, size, marked, left_multiple, right_multiple
                )
                if fixed + preliminary < FLOOR:
                    continue
                if not excludes_profile(clique, p, left_skip, right_skip, marked, size - marked,
                                        left_multiple, right_multiple, FLOOR - fixed):
                    found = True
                    break
            if found:
                break
        (residual if found else closed).append([p, marked])
    return dict(clique=clique, before=candidates, closed=closed, residual=residual)


def verify():
    rows = []
    for clique in (3, 4, 5):
        before = PREVIOUS["verify_clique"](clique, ORDER)["residual"]
        rows.append(verify_clique(clique, before))
    assert [(len(row["before"]), len(row["closed"]), len(row["residual"])) for row in rows] == [
        (45, 12, 33), (17, 16, 1), (19, 11, 8),
    ]
    return dict(authored_by="EPISTEME", order=ORDER, floor=FLOOR, results=rows)


if __name__ == "__main__":
    print(json.dumps(verify(), ensure_ascii=False, indent=2))

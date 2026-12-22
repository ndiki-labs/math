"""Vérifier les budgets du triangle à l’ordre 45 de C13."""

from functools import cache
from itertools import combinations, product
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


anchor_budgets = PREVIOUS["anchor_budgets"]


@cache
def points(p, n):
    return tuple(pos for pos in combinations(range(p + 1), n)
                 if all(not 3 <= j - i <= p - 7 for i, j in combinations(pos, 2)))


@cache
def geometry(p, a, c):
    walk = V['paths'](p, a, c)
    ends = [choice for choice in product(
        [(0,), (0, 1)], [(0,), (1,), (2,), (0, 1), (0, 2), (1, 2)]
    ) if ((len(choice[0]) == len(choice[1]) == 1 and choice[1] in ((0,), (1,)))
          or len(choice[0]) != 1 or len(choice[1]) != 1)
          and (p != 11 or not set(choice[0]) & set(choice[1]))
          and not (any(x != y for x, y in product(*choice))
                   and any(9 <= d < p for d in walk[0][1]))]
    link = [[set() for _ in range(p+1)] for _ in range(p+1)]
    for x, y in product(range(p+1), repeat=2):
        link[x][y].add(abs(x-y))
        if a < 0:
            continue
        for u, v in ((a, p-c), (p-c, a)):
            if not V['interval'](x,u) & V['interval'](y,v):
                link[x][y].add(abs(x-u)+1+abs(v-y))
    return walk, ends, link


@cache
def forbidden_lengths(p, a, c, flags, minimum):
    walk, ends, link = geometry(p, a, c)
    surviving = set()
    for left, right in ends:
        if (len(left) == 2, len(right) == 2) != flags:
            continue
        ends_now = (left, right)
        allowed = [(s, None) for s in points(p, minimum)]
        for s, alpha in product(points(p, minimum-1), range(3)):
            if any(9 <= d+1 < p for v in s for side in (0,1) for d in walk[v][side]
                   if any(alpha!=w for w in ends_now[side])):
                continue
            allowed.append((s,alpha))
        for length in (1, 2):
            if length in surviving:
                continue
            for (s,alpha),(t,beta) in product(allowed, repeat=2):
                if any(11-length in link[x][y] or 9 <= p-abs(x-y)+length+2 < p
                       for x,y in product(s,t)):
                    continue
                if any(d+step==11-length for anchor,positions in ((alpha,t),(beta,s)) if anchor is not None
                       for v in positions for side in (0,1) for d in walk[v][side] for w in ends_now[side]
                       for step in ((0,) if w==anchor else (1,2))):
                    continue
                if alpha is not None and beta is not None and 11-length in ((0,) if alpha==beta else (1,2)):
                    continue
                surviving.add(length)
                break
    return tuple(r for r in (1, 2) if r not in surviving)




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
    high_certificates = []
    for strong in range(4, plain_base + 1):
        forbidden = forbidden_lengths(p, a, c, (left_multiple, right_multiple), strong)
        fallback = (p == 11 and strong == 5) or (p == 12 and strong == 6)
        if 2 not in forbidden and not fallback:
            continue
        stable = 1 in forbidden
        budgets = [rest(clique, size - h) + size - (h if stable else 0) for h in range(light+1)]
        high_certificates.append((strong, budgets))
    high_credit = {edges: max((light - max(h for h, cutoff in enumerate(budgets) if edges <= cutoff))
                              * (plain_base - strong + 1)
                              for strong, budgets in high_certificates)
                   for edges in range(profile_cap + 1)} if high_certificates else {}
    for core_marks, core_light, max_mark, max_plain, max_cut in core_budgets(clique, marked, light):
        if core_marks == 0:
            max_cut = min(max_cut, 4 * (size - 8) + 16)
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
                    plain_credit = max(plain_credit, high_credit.get(edges, 0))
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
    candidates = [[p, count] for p, limit in ((11, 25), (12, 3), (13, 2))
                  for count in range(limit + 1)]
    result = verify_clique(3, candidates)
    assert result['closed'] == [[11, count] for count in range(16, 20)]
    assert len(result['before']) == 33 and len(result['residual']) == 29
    return dict(authored_by='EPISTEME', order=45, floor=FLOOR, ceiling_of_closed=FLOOR - 1,
                empty_cut_cap=4 * (30 - 8) + 16, **result)


if __name__ == "__main__":
    print(json.dumps(verify(), ensure_ascii=False, indent=2))

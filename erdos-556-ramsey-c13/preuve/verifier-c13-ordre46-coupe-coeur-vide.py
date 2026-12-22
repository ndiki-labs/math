"""Rejouer le budget du 4-cœur vide dans les coupes du reste de C13."""

from functools import cache
from itertools import product
import json
from math import comb
from pathlib import Path
from runpy import run_path
from sys import argv

ROOT = Path(__file__).parent
MOTIF = run_path(str(ROOT / "verifier-c13-ordre46-motifs-ancrages-fixes.py"))
BASE, EAR, RAW, FLOOR = (MOTIF[key] for key in ("BASE", "EAR", "RAW", "FLOOR"))
ends_for, candidate_bounds, budget = (MOTIF[key] for key in ("ends_for", "candidate_bounds", "budget"))
V = EAR
PRIOR = RAW["PREVIOUS"]
attach, rest, anchor_budgets, marked_column_cap, endpoint_counts, light_core_degree = (
    PRIOR[key] for key in ("attach", "rest", "anchor_budgets", "marked_column_cap", "endpoint_counts", "light_core_degree")
)


@cache
def cut_budgets(clique, marked, light):
    budgets = PRIOR["core_budgets"](clique, marked, light)
    if min(marked, light) < 3:
        return budgets
    empty, *nonempty = budgets
    core_marks, core_light, mark_edges, light_edges, cut_edges = empty
    assert (core_marks, core_light) == (0, 0)
    empty = (0, 0, mark_edges, light_edges, min(cut_edges, 3 * (marked + light - 3)))
    return (empty, *nonempty)


@cache
def excludes_with_cut(clique, p, a, c, marked, light, left_multiple, right_multiple, required):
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
    for core_marks, core_light, max_mark, max_plain, max_cut in cut_budgets(clique, marked, light):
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
                near_maximum = (
                    not core_marks and degree == 4 and min(marked, light) >= 4
                    and cut >= 3 * (size - 3) - 2
                )
                if near_maximum:
                    odd_returns = (1, 3, 5, 7) if cut >= 3 * (size - 3) - 1 else (1, 3, 5)
                    light_cap = plain(odd_returns)
                    mark_cap = attach(p, threshold, a, c, (0, 2, 4, 6))
                    fixed = max(fixed, light * (plain_base - light_cap))
                    mark_credit = max(
                        mark_credit,
                        marked * (mark_base - mark_cap) + max(
                            count * (mark_cap - attach(p, threshold, a, c, (0, 2, 4, 6, length)))
                            for length, count in counts
                        ),
                    )
                for edges_plain in range(below, upper + 1):
                    edges = edges_mark + cut + edges_plain
                    minimum = light_core_degree(clique, marked, light, edges_plain, cut)
                    plain_credit = max(fixed, max(max(0, minimum - q + 2) * plain_gain[q] for q in (2, 3, 4)))
                    if near_maximum:
                        plain_credit = max(
                            plain_credit,
                            light * (plain_base - light_cap) + max(
                                max(0, minimum - r + 2) * (light_cap - plain((*odd_returns, r)))
                                for r in (2, 3, 4)
                            ),
                        )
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


def profile_cap(clique,length,marked):
    size=45-clique-length
    threshold=12-clique
    old = excludes_with_cut
    worst=0
    for skip in range(-1,11-clique):
        for (a,c),flags in product(BASE["CHORDS"]["offsets"](skip),product((False,True),repeat=2)):
            chords=BASE["CHORDS"]["ceiling"](length,a,c) if clique==3 else EAR["chords"](length,threshold,skip)
            if chords is None:
                continue
            fixed=comb(clique,2)+length+chords+EAR["clique_incidence"](clique,length,a,c,*flags)
            coarse=fixed+EAR["remainder_ceiling"](clique,length,a,c,size,marked,*flags)
            if coarse<FLOOR or old(clique,length,a,c,marked,size-marked,*flags,FLOOR-fixed):
                continue
            for left,right in ends_for(clique,*flags):
                limits=candidate_bounds(clique,length,a,c,left,right)
                if limits is None:
                    continue
                incidence,*supports=limits
                if supports[1]<0 and marked:
                    continue
                new_fixed=min(fixed,comb(clique,2)+length+chords+incidence)
                ceiling=new_fixed+budget(clique,size,marked,*supports)
                if ceiling>=FLOOR and not old(clique,length,a,c,marked,size-marked,*flags,FLOOR-new_fixed):
                    return None
                worst=max(worst,min(ceiling,FLOOR-1))
    return worst

def verify(previous):
    assert previous["order"] == BASE["ORDER"] and previous["floor"] == FLOOR
    rows = []
    for family in previous["results"]:
        clique = family["clique"]
        excluded, residual = [], []
        for profile in family["residual"]:
            if clique == 3:
                residual.append(profile)
                continue
            upper = profile_cap(clique, profile["length"], profile["marked"])
            if upper is None:
                residual.append(profile)
            else:
                assert upper < FLOOR
                excluded.append(dict(length=profile["length"], marked=profile["marked"], ceiling=upper))
        rows.append(dict(clique=clique, excluded=excluded, residual=residual))
    assert [(len(row["excluded"]), len(row["residual"])) for row in rows] == [(0, 39), (11, 1), (8, 3)]
    return dict(authored_by="EPISTEME", order=BASE["ORDER"], floor=FLOOR, results=rows)


if __name__ == "__main__":
    print(json.dumps(verify(json.loads(Path(argv[1]).read_bytes())), ensure_ascii=False, indent=2))

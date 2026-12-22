"""Coupler les hauts supports et les marques du triangle à l’ordre 49."""

from functools import cache
import json
from pathlib import Path
from runpy import run_path
from sys import argv

ROOT = Path(__file__).parent
SHARED = run_path(str(ROOT / "verifier-c13-ordre49-marque-fixee.py"))
BASE = SHARED["BASE"]
ENGINE = SHARED["ENGINE"]
support_catalog = SHARED["support_catalog"]
active_cut = ()
current_cut = ()


@cache
def square_at_most_ten(length, a, c, left, right, extra, contact):
    plain, _ = support_catalog(length, a, c, left, right, extra, contact)
    triples = [row for row in plain if row[0] == 3]
    doubles_or_triples = [row for row in plain if row[0] in (2, 3)]
    for index, (_, _, same, cross) in enumerate(triples):
        for _, mask, _, other_cross in triples[index:]:
            if same & mask:
                continue
            forbidden = cross | other_cross
            for _, first, other_same, _ in triples:
                if forbidden & first:
                    continue
                if any(not (forbidden | other_same) & second for _, second, _, _ in doubles_or_triples):
                    return False
    return True


@cache
def no_two_triples(length, a, c, left, right, extra, contact):
    plain, _ = support_catalog(length, a, c, left, right, extra, contact)
    triples = [row for row in plain if row[0] == 3]
    same = not any(not x[2] & y[1] for x in triples for y in triples)
    opposite = not any(not x[3] & y[1] for x in triples for y in triples)
    return same, opposite


@cache
def cap_plain_cut(x, y, cap_x, cap_y, even, odd, ten, no_same, no_cross):
    simple = x * cap_x + y * cap_y
    if ten and min(x, y) >= 2:
        simple = min(simple, 3 * max(x, y) + 2 * min(x, y))
    if no_same or no_cross:
        candidates = []
        for top_x in range(cap_x + 1 if x else 1):
            for top_y in range(cap_y + 1 if y else 1):
                if x and y and (top_x + top_y > odd or no_cross and min(top_x, top_y) >= 3):
                    continue
                bound_x = min(top_x, even - top_x) if x >= 2 else 0
                bound_y = min(top_y, even - top_y) if y >= 2 else 0
                if no_same and top_x >= 3:
                    bound_x = min(bound_x, 2)
                if no_same and top_y >= 3:
                    bound_y = min(bound_y, 2)
                if bound_x >= 0 and bound_y >= 0:
                    candidates.append(top_x + top_y + max(0, x - 1) * bound_x + max(0, y - 1) * bound_y)
        simple = min(simple, max(candidates, default=-1))
    return simple


def triangle_square_cut(n, marks, low, high, a, b, even, odd, ten, no_same, no_cross):
    best = -1
    for i in range(min(a, marks) + 1):
        for j in range(max(0, a + b - (n - marks) - i), min(b, marks - i) + 1):
            x, y = a - i, b - j
            if i >= 2 and even[2] < 0 or j >= 2 and even[2] < 0 or i and j and odd[2] < 0:
                continue
            outside = (n - marks - x - y) * low
            if i + j == 1:
                if j:
                    x, y = y, x
                for marked_degree in range(2, high + 1):
                    cap_x = min(low, even[1]-marked_degree) if x else 0
                    cap_y = min(low, odd[1]-marked_degree) if y else 0
                    if min(cap_x, cap_y) < 0:
                        continue
                    simple = cap_plain_cut(x, y, cap_x, cap_y, even[0], odd[0], ten, no_same, no_cross)
                    if simple >= 0:
                        best = max(best, simple + marked_degree + (marks - 1) * high + outside)
            else:
                simple = cap_plain_cut(x, y, low, low, even[0], odd[0], ten, no_same, no_cross)
                if simple >= 0:
                    best = max(best, simple + marks * high + outside)
    return best




def pair_caps(length, a, c, left, right, extra=None, contact=None):
    original = BASE["pair_caps"](length, a, c, left, right, extra, contact)
    if original is None:
        return None
    caps, remotes = original
    even, odd = caps[-2:]
    same, opposite = no_two_triples(length, a, c, left, right, extra, contact)
    ten = max(even[0], odd[0]) <= 6 and square_at_most_ten(length, a, c, left, right, extra, contact)
    cut = (ten, same and even[0] <= 6, opposite and odd[0] <= 6)
    return caps, (*remotes[:-1], cut, remotes[-1])


def bound_cleaned_sides(n, marks, low, high, a, b, even, odd):
    baseline = BASE["bound_cleaned_sides"](n, marks, low, high, a, b, even, odd)
    if any(active_cut):
        return min(baseline, triangle_square_cut(n, marks, low, high, a, b, even, odd, *active_cut))
    return baseline


@cache
def common_neighbours_for_cut(n, edges, marks, low, high, even, odd, cut):
    global active_cut
    active_cut = cut
    try:
        return BASE["cap_from_common_neighbours"].__wrapped__(n, edges, marks, low, high, even, odd)
    finally:
        active_cut = ()


def common_neighbours(n, edges, marks, low, high, even, odd):
    return common_neighbours_for_cut(n, edges, marks, low, high, even, odd, current_cut)


@cache
def remainder_budget(n, marks, low, high, restrictions, mark_credits):
    global current_cut
    current_cut = restrictions[1][-2]
    try:
        return BASE["remainder_budget"].__wrapped__(n, marks, low, high, restrictions, mark_credits)
    finally:
        current_cut = ()


def verify(marks_to_replay=()):
    data = json.loads((ROOT / "certificat-c13-ordre49-marque-fixee.json").read_bytes())
    triangle, = [row for row in data["cliques"] if row["clique"] == 3]
    ENGINE.update(pair_caps=pair_caps, bound_cleaned_sides=bound_cleaned_sides,
                  cap_from_common_neighbours=common_neighbours, remainder_budget=remainder_budget,
                  COMMON_NEIGHBOURS=True, CHECK_SQUARE=False)
    profile = BASE["configure"](3)
    excluded, residual = [], []
    for row in triangle["residual"]:
        length, marks = row["length"], row["marked"]
        if marks_to_replay and marks not in marks_to_replay:
            continue
        assert length == 11
        with_square = marks <= 1
        if ENGINE["CHECK_SQUARE"] != with_square:
            ENGINE["CHECK_SQUARE"] = with_square
            remainder_budget.cache_clear()
            ENGINE["anchored_cap"].cache_clear()
            ENGINE["cap_with_prescribed_paths"].cache_clear()
        ceiling = profile(49, length, marks, 392, depth=5, mark_credits=True)
        if ceiling is None:
            residual.append(row)
        else:
            assert ceiling < 392
            excluded.append(dict(**row, ceiling=ceiling))
    return dict(authored_by="EPISTEME", order=49, clique=3, floor=392,
                excluded=excluded, residual=residual)


if __name__ == "__main__":
    print(json.dumps(verify(tuple(map(int, argv[1:]))), ensure_ascii=False, indent=2))

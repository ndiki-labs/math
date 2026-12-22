#!/usr/bin/env python3
"""Exact arithmetic for the large-block pivot on C11."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb
from pathlib import Path
from runpy import run_path
import json

HERE = Path(__file__).resolve().parent
DENSE = run_path(str(HERE / "verify-dense-block.py"))
BLOCK40 = run_path(str(HERE / "block40_support.py"))
extremal = DENSE["extremal"]
brandt = BLOCK40["brandt"]


def short_cap(n):
    return comb(n, 2) if n <= 10 else DENSE["kopylov"](n, 11)


@cache
def remainder_cap(b, n):
    """Edge bound for an induced remainder, using prior bipartite exclusions."""
    if n < 20:
        return extremal(n)
    nonbipartite = max(brandt(n), DENSE["block_budget"](n - 1, n, short_cap))
    # The whole-G argument of C11-BLOCK35 excludes these bipartite budgets.
    global_floors = {26: 160, 27: 169, 28: 178, 29: 188, 30: 198, 31: 208, 32: 219}
    bipartite = min(n * n // 4, global_floors.get(n, n * n // 4 + 1) - 1)
    if b == 40:
        bipartite = min(bipartite, BLOCK40["DENSE_FLOORS"].get(n, bipartite + 1) - 1)
    if n > 20:
        # Apply the BFG degree bound to any denser nonbipartite remainder
        # with circumference >=11, and remove one vertex.
        short = DENSE["block_budget"](n - 1, n, short_cap)
        nonbipartite = min(nonbipartite, max(short, remainder_cap(b, n - 1) + (n + 1) // 3))
    return min(extremal(n), max(nonbipartite, bipartite))


def complete_seven():
    """Exclude a K7,7 in b=41 using two enlargements of a complete seed."""
    b, floor, seed, square = 41, 274, 14, 49
    first, second = [], []
    for k in range(29 - seed):
        low = floor - square - (b - seed) - 6 * k
        if low > remainder_cap(b, b - seed):
            first.append([k, low, remainder_cap(b, b - seed)])
            continue
        j, r = seed + k, b - seed - k
        for x in range(k + 1):
            y = k - x
            if 7 + max(x, y) > 15:
                continue
            low = floor - (7 + x) * (7 + y) - r - (28 - j) * max(x, y)
            cap = remainder_cap(b, r)
            assert low > cap, (k, x, y, r, low, cap)
            second.append([k, x, y, r, low, cap])
    return {"first_layer": first, "second_layer": second, "excluded": True}


@cache
def zarankiewicz_cap(a, c, t):
    """Use convexity of binomial coefficients for both orientations."""
    if min(a, c) < t:
        return a * c

    def possible(e, side, opposite):
        d, high = divmod(e, side)
        return (side - high) * comb(d, t) + high * comb(d + 1, t) <= (t - 1) * comb(opposite, t)

    return next(e for e in range(a * c, -1, -1) if possible(e, a, c) and possible(e, c, a))


@cache
def rectangle_cap(a, c, t):
    if min(a, c) < t:
        return a * c
    # At most t-1 vertices on the larger side may be adjacent to everyone.
    return min(zarankiewicz_cap(a, c, t), a * c - (max(a, c) - t + 1))


def attachment_gain(u, v, s, t):
    gain = u + v
    if u and s >= 2:
        gain = max(gain, (u - 1) * s + v)
    if v and t >= 2:
        gain = max(gain, u + (v - 1) * t)
    if u and v and min(s, t) >= 2:
        gain = max(gain, (u - 1) * s + (v - 1) * t + 1)
    return gain


@cache
def capped_seed_incidence(count, side, maximum, quota):
    return max(min(count * maximum,
                   count * (side - 5) + count - strong + min(5 * quota, strong * min(5, maximum)))
               for strong in range(count + 1))


@cache
def fixed_cut(a, c, x, y, s, t, biclique):
    """Core plus edges from the multiple attachments, away from single attachments."""
    capacity = a + c - 10
    strong_cut = max(capped_seed_incidence(x, a, s, inside) +
                     capped_seed_incidence(y, c, t, capacity - inside)
                     for inside in range(capacity + 1))
    missing = 2 * (bool(x) + bool(y)) - bool(x and y)
    return min(a * c + attachment_gain(x, y, s, t),
               min(a * c - missing, rectangle_cap(a, c, biclique)) + strong_cut)


def max_contact_bounds(b, floor, biclique):
    rows = {}
    for a in range(5, 16):
        for c in range(5, min(a, 28 - a) + 1):
            m, r = a + c, b - a - c
            s, t = a - (5 if c == 5 else 2), c - (5 if a == 5 else 2)
            possible = rows.setdefault(m, {
                "tested_side_sizes": [], "first_layer_profiles_reaching_floor": 0,
                "second_layer_profiles_reaching_floor": 0, "peak_before_rectangle_caps": 0,
                "witness_relaxation_profile": None,
            })
            possible["tested_side_sizes"].append([a, c])
            for u in range(17 - c):
                for v in range(17 - a):
                    for p in range(r - u - v):
                        i = c + u + bool(p)
                        if p == 1 or i > 16 or (i == 16 and p > 9):
                            continue
                        for q in range(r - u - v - p):
                            j = a + v + bool(q)
                            z = r - u - v - p - q
                            if q == 1 or j > 16 or (j == 16 and q > 9) or i == j == 16:
                                continue
                            if z > 10 and min(i, j) >= 15 and max(i, j) == 16:
                                continue
                            exterior_cap = min(remainder_cap(b, r),
                                               rectangle_cap(u, v, biclique) +
                                               z * max(u + p, v + q) + min(extremal(p), 4 * p) +
                                               min(extremal(q), 4 * q) + extremal(z))
                            if a * c + p + q + attachment_gain(u, v, s, t) + exterior_cap < floor:
                                continue
                            possible["first_layer_profiles_reaching_floor"] += 1
                            second_layer(possible, (b, floor, biclique), (a, c, r, s, t),
                                         (u, v, p, q, z, exterior_cap))
    return rows


def second_layer(record, problem, core, first):
    b, floor, biclique = problem
    a, c, r, s, t = core
    u, v, p, q, z, exterior_cap = first
    for x, y in product(range(u + 1 if s >= 2 else 1), range(v + 1 if t >= 2 else 1)):
        i, j = u - x, v - y
        slack_a, slack_c = 16 - a - y, 16 - c - x
        cut = i + j + p + q + fixed_cut(a, c, x, y, s, t, biclique)
        if cut + exterior_cap < floor:
            continue
        left_sizes = range(j + z + 1) if x else (0,)
        right_sizes = range(i + z + 1) if y else (0,)
        inner_cap = rectangle_cap(x, y, biclique)
        for f, g in product(left_sizes, right_sizes):
            z_f, z_g = max(0, f - j), max(0, g - i)
            if z_f + z_g > z:
                continue
            if (slack_c <= 1 and z > f + 10 * slack_c) or (slack_a <= 1 and z > g + 10 * slack_a):
                continue
            w = r - x - y - f - g
            assert w >= p + q
            fixed = inner_cap + remainder_cap(b, w) + p * g + q * f + (w - p - q) * max(f, g)
            left_cap, right_cap = u + p, v + q
            no_second_contact_cap = max(left_cap - x, right_cap - y)
            z_cut_cap = (z_f * left_cap + z_g * right_cap +
                         (z - z_f - z_g) * max(left_cap, right_cap))
            # At most f+g vertices of Z see X or Y, with the displayed lower
            # bounds on the counts of these orientations.
            z_cut_cap = min(z_cut_cap, z * max(left_cap, right_cap) -
                            max(0, z - f - g) * (max(left_cap, right_cap) - no_second_contact_cap))
            first_budget = (u * v + z_cut_cap + min(extremal(p), 4 * p) +
                            min(extremal(q), 4 * q) + extremal(z))
            for k in active_counts(f, j, slack_a):
                left = min(extremal(k), 4 * k) + k
                for l in active_counts(g, i, slack_c):
                    right = min(extremal(l), 4 * l) + l
                    quiet_f, quiet_g = f - k, g - l
                    if a + quiet_f + bool(k) > 16 or c + quiet_g + bool(l) > 16:
                        continue
                    before = fixed + left + right + x * quiet_f + y * quiet_g + quiet_f * quiet_g
                    after = (fixed + left + right + rectangle_cap(x, quiet_f, biclique) +
                             rectangle_cap(y, quiet_g, biclique) +
                             rectangle_cap(quiet_f, quiet_g, biclique))
                    record["peak_before_rectangle_caps"] = max(
                        record["peak_before_rectangle_caps"], cut + min(exterior_cap, before))
                    missing = (x * quiet_f - rectangle_cap(x, quiet_f, biclique) +
                               y * quiet_g - rectangle_cap(y, quiet_g, biclique))
                    cap = cut + min(exterior_cap, after, first_budget - missing)
                    if cap >= floor:
                        record["second_layer_profiles_reaching_floor"] += 1
                        prior = record["witness_relaxation_profile"]
                        if prior is None or cap > prior["edge_cap"]:
                            record["witness_relaxation_profile"] = {
                                "parts": [a, c], "first_layer": [u, v, p, q, z],
                                "second_layer": [x, y, f, g, k, l, w], "edge_cap": cap,
                            }


@cache
def active_counts(total, other_quiet, slack):
    in_z = total - other_quiet
    return tuple(k for k in range(total + 1)
                 if k != 1 and in_z <= k + slack and not (slack == 1 and in_z >= 2 and in_z > k))


def linear_forest(pairs):
    if len(set(pairs)) != len(pairs):
        return False
    degrees = Counter(vertex for pair in pairs for vertex in pair)
    # With two or three edges, the only possible cycle has three vertices.
    return max(degrees.values()) <= 2 and len(degrees) > len(pairs)


def clique_ears():
    # At K8, three 4-subsets contain three pairs in a linear forest.
    # At K9, two 3-subsets contain different pairs.
    checks = []
    for size, count, threshold in ((8, 3, 4), (9, 2, 3)):
        subsets = list(combinations(range(size), threshold))
        pairs = [list(combinations(row, 2)) for row in subsets]
        for rows in product(pairs, repeat=count - 1):
            assert any(linear_forest(choice) for choice in product(pairs[0], *rows))
        checks.append([size, threshold, len(pairs) ** (count - 1)])
    rows = []
    for b, floor in ((40, 273), (41, 274)):
        for size, minimum, extra in ((8, 11, 10), (9, 10, 6)):
            budgets = []
            for length in range(minimum, b - size + 2):
                r = b - size - length + 1
                cap = comb(size, 2) + length - 2 + 2 * size + 3 * r + extra + extremal(r)
                assert cap < floor
                budgets.append([length, r, cap])
            rows.append({"block_order": b, "clique_order": size, "ear_budgets": budgets,
                         "best_edge_cap": max(row[2] for row in budgets)})
    return {"insertion_checks": checks, "long_ear_branches": rows,
            "k8_ear3_remaining": True, "k9_excluded": True}


def hereditary():
    bounds = {20: 91}
    for n in range(21, 42):
        step = 9 if n <= 30 else 10 if n <= 32 else 8
        bounds[n] = bounds[n - 1] + step
    assert DENSE["block_budget"](19, 20, short_cap) == brandt(20) == bounds[20]
    rows = {}
    for n, limit in bounds.items():
        bip = max((zarankiewicz_cap(a, n - a, 5)
                   for a in range((n + 1) // 2, min(16, n - 1) + 1)), default=None)
        assert bip is None or bip <= limit, (n, bip, limit)
        entry = {"edge_cap": limit, "bipartite_edge_cap": bip}
        rows[n] = entry
        if n == 20:
            continue
        delta = limit - bounds[n - 1] + 1
        entry["minimum_degree_of_minimal_counterexample"] = delta
        assert limit + 1 > 5 * (n - 1)
        entry["excluded_by_bfg"] = 3 * delta >= n + 2
        entry["triangle_free_excluded_by_brandt"] = 3 * delta > n and min(2 * (n - 16), n) >= 11
        entry["max_odd_girth_if_triangle_free"] = max((g for g in range(5, n, 2) if delta * g <= 2 * n), default=None)
        splits = [(s, a, n + s - a) for s in range(3)
                  for a in range(delta + 1, (n + s) // 2 + 1) if n + s - a < n]
        cap = max((bounds.get(a, extremal(a)) + bounds.get(c, extremal(c)) for _, a, c in splits),
                  default=0)
        assert cap <= limit
        entry["cut_at_most_two_edge_cap"] = cap
    assert bounds[40] == 265 < 273 and bounds[41] == 273 < 274
    assert rows[32]["bipartite_edge_cap"] == 201
    assert [n for n in range(21, 42) if rows[n]["excluded_by_bfg"]] == [*range(21, 29), 31]
    return rows


def main():
    BLOCK40["dense_cores"](DENSE)
    six = BLOCK40["complete_six_core"]()
    assert six["excluded"]
    seven = complete_seven()
    core40 = max_contact_bounds(40, 273, 6)
    core41 = max_contact_bounds(41, 274, 7)
    assert not any(row["second_layer_profiles_reaching_floor"] for row in core40.values())
    survivors = [n for n, row in sorted(core41.items()) if row["second_layer_profiles_reaching_floor"]]
    result = {"schema_version": "episteme.research.erdos-556-c11-block40-41-pivot.v1",
              "induced_k55_order_40_excluded": True,
              "induced_k55_order_41_remaining_maximal_core_orders": survivors,
              "induced_k55_tables": {40: core40, 41: core41},
              "induced_k66_order_40_replayed_rows": len(six["second_layer_complement_thresholds"]),
              "induced_k77_order_41": seven,
              "cliques": clique_ears(), "conditional_hereditary_reduction": hereditary(),
              "remaining_largest_block_orders": [40, 41]}
    print(json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

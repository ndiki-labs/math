#!/usr/bin/env python3
"""Exclude an induced K5,5 in the order-41 block by coupling attachment rectangles."""

from functools import cache
from itertools import product
from pathlib import Path
from runpy import run_path
import json

HERE = Path(__file__).resolve().parent
PIVOT = run_path(str(HERE / "verify-block40-41-pivot.py"))
extremal = PIVOT["extremal"]
attachment_gain = PIVOT["attachment_gain"]
fixed_cut = PIVOT["fixed_cut"]
active_counts = PIVOT["active_counts"]

ORDER = 41
FLOOR = 274
CORE_ORDERS = range(14, 20)


def rectangle(a, c):
    return PIVOT["rectangle_cap"](a, c, 7)


def remainder(n):
    return PIVOT["remainder_cap"](ORDER, n)


@cache
def attachments_to_good_side(side, opposite, number, maximum, seed_defect):
    """Maximum cut to one side subject to the size of a smaller induced core."""
    best = 0
    for bad in range(min(side - 5, seed_defect // 3) + 1):
        good = side - bad
        quota = opposite + bad - 5
        other = min(maximum, max(side - 5, bad + 1))
        for anchored in range(number + 1):
            good_contacts = min(good * quota, anchored * good)
            anchored_edges = min(anchored * maximum, anchored * bad + good_contacts)
            best = max(best, anchored_edges + (number - anchored) * other)
    return best


@cache
def coupled_core_cut(a, c, x, y, s, t):
    """Bound core edges and the two multiple-attachment cuts jointly."""
    best = 0
    for missing in range(a * c - rectangle(a, c), a * c - 24):
        internal = a * c - missing
        if internal + x * min(s, missing) + y * min(t, missing) <= best:
            continue
        for defect_a in range(min(missing, 5 * (a - 5)) + 1):
            for defect_c in range(min(missing - defect_a, 5 * (c - 5)) + 1):
                max_x = min(s, max(min(a - 5, defect_a), missing - defect_a))
                max_y = min(t, max(min(c - 5, defect_c), missing - defect_c))
                if (x and max_x < 2) or (y and max_y < 2):
                    continue
                edges_x = attachments_to_good_side(a, c, x, max_x, defect_a)
                edges_y = attachments_to_good_side(c, a, y, max_y, defect_c)
                best = max(best, internal + edges_x + edges_y)
    return best


def first_layers(a, c, outside, s, t):
    """Generate admissible first-layer types and reproduce their edge bounds."""
    for u, v in product(range(17 - c), range(17 - a)):
        for p in range(outside - u - v):
            size_a = c + u + bool(p)
            if p == 1 or size_a > 16 or (size_a == 16 and p > 9):
                continue
            for q in range(outside - u - v - p):
                size_c = a + v + bool(q)
                z = outside - u - v - p - q
                if q == 1 or size_c > 16 or (size_c == 16 and q > 9) or size_a == size_c == 16:
                    continue
                if z > 10 and min(size_a, size_c) >= 15 and max(size_a, size_c) == 16:
                    continue
                active_edges = min(extremal(p), 4 * p) + min(extremal(q), 4 * q)
                peripheral = min(remainder(outside),
                                 rectangle(u, v) + z * max(u + p, v + q) + active_edges + extremal(z))
                if a * c + p + q + attachment_gain(u, v, s, t) + peripheral >= FLOOR:
                    yield u, v, p, q, z, active_edges, peripheral


def second_layers(a, c, s, t, first):
    """Replay both old cuts and emit precisely the old surviving profiles."""
    u, v, p, q, z, active_edges, peripheral = first
    for x, y in product(range(u + 1 if s >= 2 else 1), range(v + 1 if t >= 2 else 1)):
        i, j = u - x, v - y
        slack_a, slack_c = 16 - a - y, 16 - c - x
        single = i + j + p + q
        old_cut = single + fixed_cut(a, c, x, y, s, t, 7)
        if old_cut + peripheral < FLOOR:
            continue
        limits_f = range(j + z + 1) if x else (0,)
        limits_g = range(i + z + 1) if y else (0,)
        for f, g in product(limits_f, limits_g):
            zf, zg = max(0, f - j), max(0, g - i)
            if zf + zg > z:
                continue
            if (slack_c <= 1 and z > f + 10 * slack_c) or (slack_a <= 1 and z > g + 10 * slack_a):
                continue
            w = i + j + p + q + z - f - g
            base = rectangle(x, y) + remainder(w) + p * g + q * f + (w - p - q) * max(f, g)
            pa, pc = u + p, v + q
            max_contact = max(pa, pc)
            max_no_second_contact = max(pa - x, pc - y)
            with_labels = zf * pa + zg * pc + (z - zf - zg) * max_contact
            with_contact_count = z * max_contact - max(0, z - f - g) * (max_contact - max_no_second_contact)
            first_budget = u * v + min(with_labels, with_contact_count) + active_edges + extremal(z)
            for k, l in product(active_counts(f, j, slack_a), active_counts(g, i, slack_c)):
                quiet_f, quiet_g = f - k, g - l
                if a + quiet_f + bool(k) > 16 or c + quiet_g + bool(l) > 16:
                    continue
                xf, yg = rectangle(x, quiet_f), rectangle(y, quiet_g)
                active_second = min(extremal(k), 4 * k) + k + min(extremal(l), 4 * l) + l
                second_budget = base + active_second + xf + yg + rectangle(quiet_f, quiet_g)
                missing = x * quiet_f - xf + y * quiet_g - yg
                exterior = min(peripheral, second_budget, first_budget - missing)
                old_cap = old_cut + exterior
                if old_cap >= FLOOR:
                    new_cut = min(old_cut, single + coupled_core_cut(a, c, x, y, s, t))
                    yield [a, c, u, v, p, q, z, x, y, f, g, k, l, w, exterior, old_cut, old_cap,
                           new_cut, new_cut + exterior]


def main():
    prior = json.loads((HERE / "block40-41-pivot-certificate.json").read_bytes())
    earlier = prior["induced_k55_tables"]["41"]
    assert prior["induced_k55_order_41_remaining_maximal_core_orders"] == list(CORE_ORDERS)
    checks = {}
    for m in CORE_ORDERS:
        rows = []
        for a, c in earlier[str(m)]["tested_side_sizes"]:
            assert 5 <= c <= a <= 15 and a + c == m
            s, t = a - (5 if c == 5 else 2), c - (5 if a == 5 else 2)
            for first in first_layers(a, c, ORDER - m, s, t):
                rows.extend(second_layers(a, c, s, t, first))
        assert len(rows) == earlier[str(m)]["second_layer_profiles_reaching_floor"]
        assert len({tuple(row[:14]) for row in rows}) == len(rows)
        old_max = max(row[-3] for row in rows)
        new_max = max(row[-1] for row in rows)
        assert old_max == earlier[str(m)]["witness_relaxation_profile"]["edge_cap"]
        assert new_max < FLOOR
        checks[m] = {"profiles": rows, "count": len(rows), "old_edge_cap": old_max,
                     "coupled_edge_cap": new_max}
    assert sum(row["count"] for row in checks.values()) == 1676
    result = {"schema_version": "episteme.research.erdos-556-c11-block41-k55.v1",
              "profile_columns": ["a", "c", "u", "v", "p", "q", "z", "x", "y", "f", "g", "k", "l", "w",
                                  "exterior_edge_cap", "old_core_and_cut_cap", "old_total_edge_cap",
                                  "coupled_core_and_cut_cap", "coupled_total_edge_cap"],
              "maximum_core_orders": checks, "induced_k55_excluded_at_block_order_41": True,
              "remaining_largest_block_orders": [40, 41],
              "hereditary_reduction_applies_to_block_orders": [40, 41],
              "remaining_minimal_orders": [n for n in range(29, 42) if n != 31]}
    print(json.dumps(result, ensure_ascii=False, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

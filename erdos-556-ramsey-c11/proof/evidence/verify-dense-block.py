#!/usr/bin/env python3
"""Check the block budgets, attachment bounds and path families for C11."""

from itertools import combinations, product
import json
from math import comb


def extremal(order):
    if order <= 10:
        return comb(order, 2)
    if order <= 17:
        return 45 + comb(order - 9, 2)
    return order * order // 4


def kopylov(order, cycle):
    return max(comb(cycle - a, 2) + a * (order - cycle + a)
               for a in (2, (cycle - 1) // 2))


def block_budget(total, max_order, cap):
    best = [0] * (total + 1)
    for cost in range(1, total + 1):
        best[cost] = max(best[cost - 1], *(best[cost - size] + cap(size + 1)
                         for size in range(1, min(cost, max_order - 1) + 1)))
    return best[total]


def block_thresholds():
    density = (comb(41, 2) + 2) // 3
    assert density == 274
    cap = block_budget(40, 30, extremal)
    assert cap == 273
    rows = []
    for b in range(31, 42):
        minimum = density - extremal(42 - b)
        longest = max(k for k in range(11, b + 1) if kopylov(b, k) < minimum)
        high_girth_cap = max(g + 2 * (b - g) + extremal(b - g) for g in range(13, b + 1, 2))
        assert high_girth_cap < minimum
        rows.append({"order": b, "min_edges": minimum, "min_circumference": longest,
                     "edge_cap_if_odd_girth_at_least_13": high_girth_cap})
    assert rows[0]["min_edges"] > (31 - 1) ** 2 // 4 + 1
    return {"density_threshold": density, "edge_cap_if_largest_block_at_most_30": cap, "rows": rows}


def peeling():
    chains = {}
    for b in range(32, 42):
        edges = 274 - extremal(42 - b)
        chain = []
        for order in range(b, 10, -1):
            if edges <= 5 * (order - 1):
                break
            chain.append([order, edges])
            if edges > (order - 1) ** 2 // 4 + 1:
                chains[b] = chain
                break
            edges -= (order + 1) // 3
    assert chains[32] == [[32, 229], [31, 218], [30, 208], [29, 198]]
    assert {b: chain[-1][0] for b, chain in chains.items()} == {
        32: 29, 33: 28, 34: 27, 35: 26, 36: 24, 37: 22,
    }
    return chains


def cone_cap(nonisolated):
    return min(extremal(nonisolated + 1), 5 * nonisolated)


def dominating_cores():
    maximum = 0
    checked = 0
    for a in range(5, 17):
        for b in range(5, a + 1):
            outside = 41 - a - b
            for i, j in product(range(17 - b), range(17 - a)):
                for p in range(outside - i - j + 1):
                    q = outside - i - j - p
                    if p == 1 or q == 1:
                        continue
                    if i + bool(p) > 16 - b or j + bool(q) > 16 - a:
                        continue
                    if (16 - b - i == 1 and p >= 10) or (16 - a - j == 1 and q >= 10):
                        continue
                    checked += 1
                    maximum = max(maximum, (a + j) * (b + i) + cone_cap(p) + cone_cap(q))
    assert maximum == 273
    # Residual rich core with sides 15,14 and an unattached vertex.
    single_attachments = 210 + 12 + extremal(12)
    two_cones = max(comb(p + 1, 2) + comb(12 - p, 2) for p in range(2, 10))
    assert (single_attachments, two_cones) == (270, 48)
    return {"dominating_core_profiles": checked, "max_edges": maximum,
            "15_plus_14_with_unattached_vertices": [single_attachments, 210 + 14 + two_cones,
                                                     210 + 15 + two_cones]}


def check_disjoint_paths(paths, a, length):
    used = set()
    endpoints = (paths[0][0], paths[0][-1])
    for path in paths:
        assert len(path) == len(set(path)) == length + 1
        assert (path[0], path[-1]) == endpoints
        for u, v in zip(path, path[1:]):
            assert (u < a) != (v < a)
            edge = tuple(sorted((u, v)))
            assert edge not in used
            used.add(edge)


def even_paths(a, b, half_length):
    width = half_length - 1
    paths = []
    for j in range(b):
        colour = 2 if b % 2 and j == b - 1 else j % 2
        middle = range(2 + colour * width, 2 + (colour + 1) * width)
        assert max(middle) < a
        right = [a + (j + k) % b for k in range(half_length)]
        paths.append([0, *[v for pair in zip(right, middle) for v in pair], right[-1], 1])
    return paths


def odd_paths(a, b, half_length):
    count = min(a, b) - 1
    return [[0, *[v for i in range(half_length) for v in (
        a + 1 + (j + i) % count, 1 + (j + 3 * i) % count
    )], a] for j in range(count)]


def rich_peeling_transition():
    rows = []
    for order, minimum in ((31, 218), (30, 208), (29, 198)):
        for a in range((order + 1) // 2, 17):
            b = order - a
            defect = a * b - minimum
            assert b >= 13 and 0 <= defect <= 22
            budget = min(a, b) - 1
            # Minimum degree at least seven supplies two neighbours among
            # sites missing at most three edges, for any endpoint.
            bad = defect // 4
            good = min(a, b) - bad
            assert 7 - bad >= 2 and good >= 8
            assert min(a, b) - 6 - 2 >= 3 and good - 3 - 2 >= 1
            for left, right in {(a, b), (b, a)}:
                for k in (3, 4):
                    even = even_paths(left, right, k)
                    odd = odd_paths(left, right, k)
                    check_disjoint_paths(even, left, 2 * k)
                    check_disjoint_paths(odd, left, 2 * k + 1)
                    assert len(even) == right and len(odd) == budget
            if order == 29:
                assert defect < budget
            else:
                for next_a, next_b in ((a - 1, b), (a, b - 1)):
                    assert next_a * next_b - (minimum - 6) < min(next_a, next_b) - 1
            rows.append({"order": order, "parts": [a, b], "missing_edges_at_most": defect,
                         "opposite_end_edge_disjoint_paths_each_length": budget})
    return rows


def witness_independence(groups, edges):
    weights = []
    complete = set()
    for i, group in enumerate(groups):
        count = sum(frozenset(pair) in edges for pair in combinations(group, 2))
        assert count in (0, comb(len(group), 2))
        weights.append(1 if count else len(group))
        for j, other in enumerate(groups[:i]):
            across = sum(frozenset((x, y)) in edges for x, y in product(group, other))
            assert across in (0, len(group) * len(other))
            if across:
                complete.add((j, i))
    return max(sum(weights[i] for i in indices) for size in range(len(groups) + 1)
               for indices in combinations(range(len(groups)), size)
               if not any(pair in complete for pair in combinations(indices, 2)))


def exact_witnesses():
    results = {}
    for label, a, b, p, q in (("rich_core_sharpness", 15, 15, 9, 2),
                               ("T11_order_28_obstruction", 13, 13, 2, 0)):
        left, right = tuple(range(a)), tuple(range(a, a + b))
        first, second = tuple(range(a + b, a + b + p)), tuple(range(a + b + p, a + b + p + q))
        edges = {frozenset(edge) for edge in product(left, right)}
        for joint, leaves in ((left[0], first), (right[0], second)):
            edges.update(map(frozenset, combinations((joint, *leaves), 2)))
            assert len(leaves) + 1 <= 10
        groups = [group for group in (left[:1], left[1:], right[:1], right[1:], first, second) if group]
        results[label] = {"order": a + b + p + q, "edges": len(edges),
                          "independence_number": witness_independence(groups, edges)}
    assert results["rich_core_sharpness"] == {"order": 41, "edges": 273, "independence_number": 16}
    assert results["T11_order_28_obstruction"] == {"order": 28, "edges": 172, "independence_number": 14}
    short_cap = block_budget(19, 20, lambda n: comb(n, 2) if n <= 10 else kopylov(n, 11))
    assert short_cap == (20 - 1) ** 2 // 4 + 1 == 91
    return {**results, "T11_at_28": 91 + 7 * 8 + 9, "short_circumference_cap_at_20": short_cap}


def main():
    print(json.dumps({
        "schema_version": "episteme.research.erdos-556-c11-dense-block.v1",
        "monochromatic_implication_status": "OPEN",
        "remaining_largest_block_orders": list(range(33, 42)),
        "block_thresholds": block_thresholds(), "peeling": peeling(),
        "rich_core_caps": dominating_cores(), "order_32_bipartite_transitions": rich_peeling_transition(),
        "exact_witnesses": exact_witnesses(),
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

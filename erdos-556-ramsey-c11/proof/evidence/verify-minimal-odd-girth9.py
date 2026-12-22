#!/usr/bin/env python3
"""Check the shortest-odd-cycle bounds and double attachments at odd girth nine."""

from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def even_arc(g, a, b):
    clockwise = (b - a) % g
    return clockwise if clockwise % 2 == 0 else g - clockwise


def attachment_graph(g, left, right):
    graph = [set() for _ in range(g + 2)]

    def join(u, v):
        graph[u].add(v)
        graph[v].add(u)

    for u in range(g):
        join(u, (u + 1) % g)
    join(g, g + 1)
    for u in left:
        join(u, g)
    for v in right:
        join(v, g + 1)
    return graph


def has_cycle(graph, length):
    def path(start, current, unused, remaining):
        if remaining == 0:
            return start in graph[current]
        return any(path(start, w, unused - {w}, remaining - 1) for w in graph[current] & unused)

    return any(path(u, u, set(range(u + 1, len(graph))), length - 1) for u in range(len(graph)))


def attachment_checks(g):
    forbidden = [*range(3, g, 2), 11]
    double = [tuple(sorted(((center - 1) % g, (center + 1) % g))) for center in range(g)]
    pair_rows = []
    for center, left in enumerate(double):
        for other_center, right in enumerate(double):
            direct = not any(3 + even_arc(g, a, b) in forbidden for a, b in product(left, right))
            graph = attachment_graph(g, left, right)
            inspected = not any(has_cycle(graph, length) for length in forbidden)
            assert direct == inspected
            if direct:
                pair_rows.append([center, other_center])
    single_rows = []
    for center, left in enumerate(double):
        for neighbor in range(g):
            graph = attachment_graph(g, left, (neighbor,))
            direct = all(3 + even_arc(g, label, neighbor) not in forbidden for label in left)
            inspected = not any(has_cycle(graph, length) for length in forbidden)
            assert direct == inspected
            if direct:
                single_rows.append([center, neighbor])
    return {"forbidden_odd_lengths": forbidden, "double_attachment_types": double,
            "compatible_double_double_edges": pair_rows, "compatible_double_single_edges": single_rows,
            "tested_local_graphs": 2 * g * g}


def check_shortest_cycle_counting():
    for g in range(5, 42, 2):
        for a, b, c in combinations_with_replacement(range(1, g - 1), 3):
            if a + b + c == g:
                assert min(length for length in (a, b, c) if length % 2) + 2 < g
        double = [(u, v) for u, v in combinations(range(g), 2) if g - even_arc(g, u, v) + 2 >= g]
        assert set(double) == {tuple(sorted((i, (i + 2) % g))) for i in range(g)}


def main():
    prior = json.loads((HERE / "block40-41-pivot-certificate.json").read_bytes())
    latest = json.loads((HERE / "block40-41-k8-certificate.json").read_bytes())
    rows = {}
    candidates = latest["remaining_minimal_orders"]
    assert candidates == [n for n in range(29, 42) if n != 31]
    check_shortest_cycle_counting()
    for n in candidates:
        entry = prior["conditional_hereditary_reduction"][str(n)]
        delta = entry["minimum_degree_of_minimal_counterexample"]
        possible = [g for g in range(5, n + 1, 2) if g != 11 and delta * g <= 2 * n]
        if entry["triangle_free_excluded_by_brandt"]:
            possible = []
        rows[n] = {"minimum_degree": delta, "possible_odd_girths_before_girth9_attachment_test": possible}
    assert [n for n, r in rows.items() if 9 in r["possible_odd_girths_before_girth9_attachment_test"]] == [41]
    nine = attachment_checks(9)
    assert nine["compatible_double_double_edges"] == nine["compatible_double_single_edges"] == []
    contacts = (rows[41]["minimum_degree"] - 2) * 9
    required_doubles = contacts - (41 - 9)
    assert contacts == 63 and required_doubles == 31 and required_doubles > 16
    seven = attachment_checks(7)
    assert {tuple(pair) for pair in seven["compatible_double_double_edges"]} == {
        (i, (i + j) % 7) for i in range(7) for j in (1, -1)
    }
    for entry in rows.values():
        entry["remaining_triangle_free_odd_girths"] = [
            g for g in entry["possible_odd_girths_before_girth9_attachment_test"] if g != 9
        ]
    result = {
        "schema_version": "episteme.research.erdos-556-c11-minimal-odd-girth9.v1",
        "odd_girth_at_least_9_excluded_in_minimal_graph": True,
        "minimum_outward_cycle_edges_at_order_41": contacts,
        "minimum_independent_double_attachments_at_order_41": required_doubles,
        "global_independence_cap": 16,
        "girth9_local_attachment_check": nine, "girth7_local_attachment_check": seven,
        "minimal_orders": rows,
    }
    print(json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

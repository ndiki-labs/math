#!/usr/bin/env python3
"""Exact local path checks and edge budgets for the odd-girth-seven branch."""

from itertools import combinations, product
from pathlib import Path
from runpy import run_path
import json

HERE = Path(__file__).resolve().parent
EARLIER = run_path(str(HERE / "verify-minimal-odd-girth9.py"))
CYCLE = 7
FORBIDDEN = (3, 5, 11)


def graph_with_heptagon(extra_vertices, extra_edges):
    graph = [set() for _ in range(CYCLE + extra_vertices)]
    for u, v in [*((i, (i + 1) % CYCLE) for i in range(CYCLE)), *extra_edges]:
        graph[u].add(v)
        graph[v].add(u)
    return graph


def mark(center):
    return ((center - 1) % CYCLE, (center + 1) % CYCLE)


def arc_test(distance, left, right):
    for a, b in product(left, right):
        if a == b:
            if distance + 2 in FORBIDDEN:
                return False
            continue
        even = EARLIER["even_arc"](CYCLE, a, b)
        arc = even if distance % 2 else CYCLE - even
        if distance + 2 + arc in FORBIDDEN:
            return False
    return True


def check_paths():
    relations = {}
    for distance, offsets in ((1, {1, 6}), (2, {0, 2, 5}), (4, {1, 6})):
        accepted = []
        path = [(j, j + 1) for j in range(CYCLE, CYCLE + distance)]
        for i, j in product(range(CYCLE), repeat=2):
            left, right = mark(i), mark(j)
            edges = [*path, *((CYCLE, a) for a in left), *((CYCLE + distance, b) for b in right)]
            graph = graph_with_heptagon(distance + 1, edges)
            allowed = not any(EARLIER["has_cycle"](graph, k) for k in FORBIDDEN)
            assert allowed == arc_test(distance, left, right)
            assert allowed == ((j - i) % CYCLE in offsets)
            if allowed:
                accepted.append([i, j])
        relations[distance] = {"tested_local_graphs": CYCLE * CYCLE, "compatible_ordered_centers": accepted}
    return relations


def check_grouping(relations):
    two = {tuple(pair) for pair in relations[2]["compatible_ordered_centers"]}
    four = {tuple(pair) for pair in relations[4]["compatible_ordered_centers"]}
    groups = [set(mark(i)) for i in range(CYCLE)]
    group_sizes = []
    for size in range(1, CYCLE + 1):
        for support in combinations(range(CYCLE), size):
            if all(pair in two for pair in combinations(support, 2)):
                assert size <= 2 and any(set(support) <= group for group in groups)
                group_sizes.append(size)
    assert group_sizes.count(1) == group_sizes.count(2) == CYCLE
    assert all((u, v) not in four for group in groups for u, v in product(group, repeat=2))
    return {"maximum_distinct_neighbor_centers": max(group_sizes),
            "allowed_center_pairs": [sorted(group) for group in groups],
            "each_center_occurs_in_two_pairs": all(sum(i in g for g in groups) == 2 for i in range(CYCLE))}


def check_cycle_insertions():
    def add_attachments(centers):
        return [(CYCLE + j, u) for j, center in enumerate(centers) for u in mark(center)]

    for i in range(CYCLE):
        j = (i + 1) % CYCLE
        edges = [(7, 8), (8, 9), (9, 10), *add_attachments([i, j, i, j])]
        assert EARLIER["has_cycle"](graph_with_heptagon(4, edges), 11)
    for i, j in combinations(range(CYCLE), 2):
        edges = [(7, 8), (9, 10), *add_attachments([i, (i + 1) % CYCLE, j, (j + 1) % CYCLE])]
        assert EARLIER["has_cycle"](graph_with_heptagon(4, edges), 11)
    return {"single_cut_three_edge_path_checks": CYCLE,
            "disjoint_edges_in_distinct_cuts_checks": CYCLE * (CYCLE - 1) // 2}


def edge_checks(prior, hereditary):
    rows = {}
    for order, state in sorted(prior["minimal_orders"].items(), key=lambda entry: int(entry[0])):
        n = int(order)
        if CYCLE not in state["remaining_triangle_free_odd_girths"]:
            continue
        m = n - CYCLE
        floor = hereditary[order]["edge_cap"] + 1
        r_cap = hereditary[str(m)]["edge_cap"]
        cut = max(floor - CYCLE - r_cap, CYCLE * (state["minimum_degree"] - 2))
        profiles = []
        for w in range(min(m, 2 * m - cut) + 1):
            d = m - w
            contacts = 2 * d + w
            within_d = d
            cross = 2 * d + 2 * w
            within_w = w * w // 4
            maximum = CYCLE + contacts + within_d + cross + within_w
            assert maximum < floor
            profiles.append([w, d, contacts, within_d, cross, within_w, maximum])
        rows[n] = {"minimum_required_edges": floor, "cycle_cut_floor": cut,
                   "maximum_possible_contacts_by_order": 2 * m,
                   "maximum_edge_cap": max((r[-1] for r in profiles), default=None),
                   "profiles": profiles}
    assert list(rows) == list(range(33, 42))
    assert [r["maximum_edge_cap"] for r in rows.values()] == [None, None, 147, 152, 157, 167, 188, 204, 222]
    return rows


def main():
    prior = json.loads((HERE / "minimal-odd-girth9-certificate.json").read_bytes())
    density = json.loads((HERE / "block40-41-pivot-certificate.json").read_bytes())
    relations = check_paths()
    grouping = check_grouping(relations)
    insertion = check_cycle_insertions()
    assert grouping["each_center_occurs_in_two_pairs"]
    assert relations[1]["compatible_ordered_centers"] == prior["girth7_local_attachment_check"]["compatible_double_double_edges"]
    result = {"schema_version": "episteme.research.erdos-556-c11-minimal-odd-girth7.v1",
              "odd_girth7_excluded_in_minimal_graph": True,
              "remaining_triangle_free_odd_girths": [5],
              "tested_path_relations": relations, "double_attachment_neighbor_grouping": grouping,
              "cycle_insertions": insertion,
              "budget_row_columns": ["vertices_with_at_most_one_contact", "double_attachment_vertices",
                                     "cycle_cut_cap", "edges_in_double_attachment_set_cap",
                                     "edges_between_the_two_sets_cap", "edges_in_other_set_cap", "total_edge_cap"],
              "edge_checks_by_order": edge_checks(prior, density["conditional_hereditary_reduction"])}
    print(json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

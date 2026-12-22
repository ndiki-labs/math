#!/usr/bin/env python3
"""Check the short-circumference and peeling refinements at block order 38."""

import json
from math import comb
from pathlib import Path
from runpy import run_path


def block_cost_profiles(budget, minimum=1):
    yield ()
    for cost in range(minimum, budget + 1):
        for suffix in block_cost_profiles(budget - cost, cost):
            yield (cost, *suffix)


def short_circumference_profiles(order, edge_floor, cap):
    rows = []
    for costs in block_cost_profiles(order - 1):
        sizes = [cost + 1 for cost in costs]
        ceiling = sum(map(cap, sizes))
        if ceiling >= edge_floor:
            rows.append({"blocks": sizes, "edge_cap": ceiling, "components": order - sum(costs)})
    return rows


def check_short_block_reinsertion():
    # In a ten-vertex block with at most six missing edges, even a nonedge
    # has degree sum at least 11. An auxiliary vertex at the path endpoints
    # lets the degree-sum closure argument supply a spanning path.
    missing_edges = 2 * comb(10, 2) - 84
    degree_sum = 2 * (10 - 1) - (missing_edges + 1)
    assert (missing_edges, degree_sum) == (6, 11)
    # If the removed vertex has degree two, 89 edges survive, hence a
    # defect of at most one across both ten-vertex blocks.
    defect_at_degree_two = 2 * comb(10, 2) - (91 - 2)
    assert defect_at_degree_two == 1
    path_families = {}
    for length in (4, 5):
        paths = [[0, *range(2, length + 1), 1], [0, *range(6, length + 5), 1]]
        used = set()
        for path in paths:
            assert len(path) == len(set(path)) == length + 1
            assert all(0 <= v < 10 for v in path)
            for u, v in zip(path, path[1:]):
                edge = tuple(sorted((u, v)))
                assert edge not in used
                used.add(edge)
        path_families[length] = paths
    assert 2 + sum(path_families) == 11
    return {"defect_budget": missing_edges, "nonedge_degree_sum_floor": degree_sum,
            "defect_at_reinserted_degree_two": defect_at_degree_two, "short_path_families": path_families}


def check_bipartite_order_19(previous):
    rows = []
    for a in range(10, 17):
        b = 19 - a
        defect = a * b - 84
        if defect < 0:
            continue
        if defect == 0:
            paths = [[0, *[x for i in range(4) for x in (a + 1 + i, 1 + i)], a]]
        elif b == 8:
            # The seven internal edge offsets modulo seven are distinct.
            shifts = (0, 2, 5, 1)
            paths = [[0, *[x for i, shift in enumerate(shifts)
                           for x in (a + 1 + (j + shift) % 7, 1 + (j + i) % 7)], a]
                     for j in range(7)]
        else:
            paths = previous["odd_paths"](a, b, 4)
        previous["check_disjoint_paths"](paths, a, 9)
        assert paths[0][0] == 0 and paths[0][-1] == a
        assert len(paths) > defect
        rows.append({"parts": [a, b], "defect_cap": defect, "edge_disjoint_paths_length_nine": len(paths)})
    assert [row["parts"] for row in rows] == [[10, 9], [11, 8], [12, 7]]
    return rows


def peeling_checks(previous):
    def short_cap(block):
        return comb(block, 2) if block <= 10 else previous["kopylov"](block, 11)

    edge_floor = 274 - previous["extremal"](4)
    assert edge_floor == 268
    rows = []
    for order in range(38, 18, -1):
        ceiling = previous["block_budget"](order - 1, order, short_cap)
        row = {"order": order, "edge_floor": edge_floor, "erdos_gallai_cap": 5 * (order - 1),
               "short_circumference_cap": ceiling, "brandt_cap": (order - 1) ** 2 // 4 + 1}
        if order >= 21:
            assert edge_floor > ceiling
        rows.append(row)
        edge_floor -= (order + 1) // 3

    assert [(r["order"], r["edge_floor"], r["short_circumference_cap"], r["brandt_cap"]) for r in rows[-4:]] == [
        (22, 105, 96, 111), (21, 98, 93, 101), (20, 91, 91, 91), (19, 84, 90, 82)]
    witness_blocks = [4, 10, 10]
    assert sum(size - 1 for size in witness_blocks) == 22 - 1
    assert sum(comb(size, 2) for size in witness_blocks) == 96
    short_twenty = short_circumference_profiles(20, 91, short_cap)
    short_nineteen = short_circumference_profiles(19, 84, short_cap)
    assert short_twenty == [{"blocks": [2, 10, 10], "edge_cap": 91, "components": 1}]
    assert short_nineteen == [{"blocks": [10, 10], "edge_cap": 90, "components": 1}]
    assert 98 - 91 == 7 > 3
    return {"schema_version": "episteme.research.erdos-556-c11-block38-peeling.v1", "block_order": 38,
            "peeling": rows, "short_circumference_order_twenty_two_witness_blocks": witness_blocks,
            "short_circumference_order_twenty_profiles": short_twenty,
            "short_circumference_order_nineteen_profiles": short_nineteen,
            "short_block_reinsertion": check_short_block_reinsertion(),
            "bipartite_order_nineteen_profiles": check_bipartite_order_19(previous),
            "remaining_first_bipartite_transition_orders": list(range(20, 33)),
            "remaining_largest_block_orders": list(range(38, 42))}


def main():
    previous = run_path(str(Path(__file__).with_name("verify-dense-block.py")))
    print(json.dumps(peeling_checks(previous), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

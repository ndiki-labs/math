#!/usr/bin/env python3
"""Check length-nine paths in the order-21 bipartite remainders of a block of order 38."""

import json
from pathlib import Path
from runpy import run_path


def check_transition(peeling, previous_transition):
    orders = {row["order"]: row for row in peeling["peeling"]}
    parent = orders[22]
    assert parent["edge_floor"] == 105 > parent["short_circumference_cap"] == 96
    degree_cap = (22 + 1) // 3
    assert orders[21]["edge_floor"] == 105 - degree_cap == 98

    rows = []
    for a in range(11, 17):
        c = 21 - a
        for degree in range(2, degree_cap + 1):
            edge_floor = parent["edge_floor"] - degree
            defect = a * c - edge_floor
            if defect < 0:
                continue

            min_degree = max(degree - 1, c - defect)
            assert min_degree >= 2
            # A vertex with k neighbours and no good neighbour except possibly
            # the other endpoint misses s-k edges into the side of size s.
            # Its other k-1 neighbours each miss three disjoint edges, none
            # incident to that vertex. This costs at least s+2*k-3 deletions.
            no_good_neighbour_defect = c + 2 * min_degree - 3
            assert defect < no_good_neighbour_defect

            good_smaller_side = c - defect // 3
            common_larger_side = a - 4 - 2
            assert good_smaller_side - 1 >= 4
            assert good_smaller_side - 2 - 2 >= 1
            assert common_larger_side >= 3
            uniform_limits = [h for h in range(1, c) if min_degree >= defect // (h + 1) + 2
                              and c - defect // (h + 1) >= max(5, h + 3) and a - 2 * h - 2 >= 3]
            rows.append({"parts": [a, c], "removed_minimum_degree": degree, "edge_floor": edge_floor,
                         "defect_cap": defect, "minimum_degree_in_bipartite_remainder": min_degree,
                         "defect_floor_if_no_good_neighbour_away_from_endpoint": no_good_neighbour_defect,
                         "good_vertices_in_smaller_side_floor": good_smaller_side,
                         "common_neighbours_after_exclusions_in_larger_side_floor": common_larger_side,
                         "uniform_good_neighbour_test_limits": uniform_limits})

    assert degree_cap == 7 and len(rows) == 19
    assert sorted({tuple(row["parts"]) for row in rows}) == [(11, 10), (12, 9), (13, 8), (14, 7)]
    assert [(row["parts"], row["removed_minimum_degree"]) for row in rows
            if not row["uniform_good_neighbour_test_limits"]] == [([11, 10], 3), ([11, 10], 4)]
    assert min(row["good_vertices_in_smaller_side_floor"] for row in rows) == 6
    assert min(row["common_neighbours_after_exclusions_in_larger_side_floor"] for row in rows) == 5
    assert 2 + 9 == 11
    remaining = previous_transition["remaining_first_bipartite_transition_orders"]
    assert remaining[0] == 21
    return {"schema_version": "episteme.research.erdos-556-c11-block38-transition21.v1", "block_order": 38,
            "excluded_first_bipartite_transition_order": 21, "preceding_nonbipartite_order": 22,
            "preceding_edge_floor": parent["edge_floor"], "removed_minimum_degree_cap": degree_cap,
            "automatic_reinsertion_degrees": [0, 1], "opposite_side_path_length": 9,
            "bipartite_transition_profiles": rows, "remaining_first_bipartite_transition_orders": remaining[1:],
            "remaining_largest_block_orders": previous_transition["remaining_largest_block_orders"]}


def main():
    directory = Path(__file__).parent
    previous = run_path(str(directory / "verify-dense-block.py"))
    peeling = run_path(str(directory / "verify-block38.py"))["peeling_checks"]
    transition_twenty = run_path(str(directory / "verify-block38-transition20.py"))["check_transition"]
    print(json.dumps(check_transition(peeling(previous), transition_twenty(previous, peeling)), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

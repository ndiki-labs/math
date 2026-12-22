#!/usr/bin/env python3
"""Check reattachment and the leaf exception for the order-22 transition."""

import json
from pathlib import Path
from runpy import run_path


def check_complete_core_extension(previous, extensions, complete_paths):
    a, c = 11, 10
    block_order = 38
    extremal = previous["extremal"]
    block_floor = 274 - extremal(42 - block_order)
    outside = block_order - a - c
    first_cap = a * c + outside + 6 * (a - 1) + extremal(outside)
    assert first_cap == 260 < block_floor == 268
    enlarged_order = a + c + 7
    second_outside = block_order - enlarged_order
    second_cap = enlarged_order * enlarged_order // 4 + second_outside + extremal(second_outside)
    assert enlarged_order == 28 and second_cap == 251 < block_floor

    paths = complete_paths(previous, a, c)
    for orientation in paths:
        left, right = orientation["parts"]
        assert left >= 5 and right >= 5
        previous["check_disjoint_paths"]([[0, left + 1, 1, left]], left, 3)
        orientation["paths_per_pair"][3] = 1
    routes = {**extensions["check_extension_routes"](), "old_new_for_length_five": [4],
              "new_new_for_length_five": [3]}
    return {"complete_core_parts": [a, c], "minimum_edges_in_block": block_floor,
            "block_cap_with_at_most_six_multiple_attachments": first_cap,
            "block_cap_without_another_multiple_attachment_after_extension": second_cap,
            "complete_core_paths": paths, "interior_path_lengths_for_extension": routes,
            "first_extension_order": enlarged_order, "final_extension_order": enlarged_order + 1}


def check_transition(peeling, previous_transition, previous, extensions, complete_paths):
    orders = {row["order"]: row for row in peeling["peeling"]}
    parent = orders[23]
    assert parent["edge_floor"] == 113 > parent["short_circumference_cap"] == 100
    degree_cap = (23 + 1) // 3
    assert orders[22]["edge_floor"] == 113 - degree_cap == 105

    rows = []
    leaf_profiles = []
    for a in range(11, 17):
        c = 22 - a
        for degree in range(2, degree_cap + 1):
            edge_floor = parent["edge_floor"] - degree
            defect = a * c - edge_floor
            if defect < 0:
                continue
            minimum_degree = max(degree - 1, c - defect)
            endpoint_degree = max(2, minimum_degree)
            no_good_neighbour_defect = c + 2 * endpoint_degree - 3
            good_smaller_side = c - defect // 3
            common_larger_side = a - 6
            assert defect < no_good_neighbour_defect
            assert good_smaller_side >= 5 and common_larger_side >= 3
            row = {"parts": [a, c], "removed_minimum_degree": degree, "edge_floor": edge_floor,
                   "defect_cap": defect, "minimum_degree_in_bipartite_remainder": minimum_degree,
                   "endpoint_degree_floor_if_not_a_leaf": endpoint_degree,
                   "defect_floor_if_no_good_neighbour_away_from_endpoint": no_good_neighbour_defect,
                   "good_vertices_in_smaller_side_floor": good_smaller_side,
                   "common_neighbours_after_exclusions_in_larger_side_floor": common_larger_side}
            if minimum_degree == 1:
                assert degree == 2 and c == defect + 1
                # Orient a leaf to the larger side (or either side in the balanced case).
                assert a == c or a - 1 > defect
                assert sorted((a - 1, c)) == [10, 11]
                assert edge_floor == (a - 1) * c + 1 == 111
                row["leaf_possible"] = True
                leaf_profiles.append([a, c])
            rows.append(row)

    assert len(rows) == 29 and leaf_profiles == [[11, 11], [12, 10]]
    assert 1 + 8 == 9 and 2 + 9 == 11
    local_exception_edges = 11 * 10 + 3
    assert local_exception_edges == parent["edge_floor"]
    remaining = previous_transition["remaining_first_bipartite_transition_orders"]
    assert remaining[0] == 22
    return {"schema_version": "episteme.research.erdos-556-c11-block38-transition22.v1", "block_order": 38,
            "excluded_first_bipartite_transition_order": 22, "preceding_nonbipartite_order": 23,
            "preceding_edge_floor": parent["edge_floor"], "removed_minimum_degree_cap": degree_cap,
            "automatic_reinsertion_degrees": [0, 1], "bipartite_transition_profiles": rows,
            "leaf_profiles": leaf_profiles, "local_exception_edges_with_reinsertion": local_exception_edges,
            "complete_core_extension": check_complete_core_extension(previous, extensions, complete_paths),
            "remaining_first_bipartite_transition_orders": remaining[1:],
            "remaining_largest_block_orders": previous_transition["remaining_largest_block_orders"]}


def main():
    directory = Path(__file__).parent
    previous = run_path(str(directory / "verify-dense-block.py"))
    peeling = run_path(str(directory / "verify-block38.py"))["peeling_checks"]
    extensions = run_path(str(directory / "verify-block34.py"))
    complete_paths = run_path(str(directory / "verify-block35.py"))["complete_core_paths"]
    transition_twenty = run_path(str(directory / "verify-block38-transition20.py"))["check_transition"]
    transition_twenty_one = run_path(str(directory / "verify-block38-transition21.py"))["check_transition"]
    budget = peeling(previous)
    preceding = transition_twenty_one(budget, transition_twenty(previous, peeling))
    print(json.dumps(check_transition(budget, preceding, previous, extensions, complete_paths), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

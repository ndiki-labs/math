#!/usr/bin/env python3
"""Check the first-bipartite transition at order 20 for the order-38 block."""

import json
from pathlib import Path
from runpy import run_path


def check_transition(previous, peeling):
    certificate = peeling(previous)
    orders = {row["order"]: row for row in certificate["peeling"]}
    parent = orders[21]
    assert parent["edge_floor"] == 98 > parent["short_circumference_cap"] == 93
    minimum = orders[20]["edge_floor"]
    degree_cap = (21 + 1) // 3
    assert minimum == 98 - degree_cap == 91

    rows = []
    for a in range(10, 17):
        c = 20 - a
        for degree in range(2, degree_cap + 1):
            edge_floor = parent["edge_floor"] - degree
            defect = a * c - edge_floor
            if defect < 0:
                continue
            bad_per_side = defect // 3
            min_degree = max(degree - 1, c - defect)
            good_smaller_side = c - bad_per_side
            common_larger_side = a - 2 * 2 - 2

            # Two good neighbours of each endpoint, before exclusions.
            assert min_degree - bad_per_side >= 2
            # Four distinct good vertices on the smaller side, excluding y.
            assert good_smaller_side - 1 >= 4
            # The last good neighbour avoids y and the first good vertex.
            assert good_smaller_side - 2 - 2 >= 1
            # At most three distinct intermediates in the larger side.
            assert common_larger_side >= 3
            rows.append({"parts": [a, c], "removed_minimum_degree": degree, "edge_floor": edge_floor,
                         "defect_cap": defect, "minimum_degree_in_bipartite_remainder": min_degree,
                         "bad_vertices_per_side_cap": bad_per_side, "good_vertices_in_smaller_side_floor": good_smaller_side,
                         "common_neighbours_after_exclusions_in_larger_side_floor": common_larger_side})

    assert degree_cap == 7 and len(rows) == 19
    assert sorted({tuple(row["parts"]) for row in rows}) == [(10, 10), (11, 9), (12, 8), (13, 7)]
    assert min(row["minimum_degree_in_bipartite_remainder"] for row in rows) == 4
    assert min(row["good_vertices_in_smaller_side_floor"] for row in rows) == 7
    assert min(row["common_neighbours_after_exclusions_in_larger_side_floor"] for row in rows) == 4
    assert 9 + 2 == 11
    return {"schema_version": "episteme.research.erdos-556-c11-block38-transition20.v1",
            "block_order": 38, "excluded_first_bipartite_transition_order": 20,
            "preceding_nonbipartite_order": 21, "preceding_edge_floor": parent["edge_floor"],
            "removed_minimum_degree_cap": degree_cap, "automatic_reinsertion_degrees": [0, 1],
            "opposite_side_path_length": 9, "bipartite_transition_profiles": rows,
            "remaining_first_bipartite_transition_orders": certificate["remaining_first_bipartite_transition_orders"][1:],
            "remaining_largest_block_orders": certificate["remaining_largest_block_orders"]}


def main():
    directory = Path(__file__).parent
    previous = run_path(str(directory / "verify-dense-block.py"))
    peeling = run_path(str(directory / "verify-block38.py"))["peeling_checks"]
    print(json.dumps(check_transition(previous, peeling), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Check all bipartite transitions for the order-33 block in the C11 reduction."""

import json
from pathlib import Path
from runpy import run_path


def transition_checks(previous):
    chain = previous["peeling"]()[33]
    extremal = previous["extremal"]
    assert chain == [[33, 238], [32, 227], [31, 216], [30, 206], [29, 196], [28, 186]]
    assert chain[0][1] == 274 - extremal(9)
    assert 33 > 2 * 16
    assert all(edges > 5 * (order - 1) for order, edges in chain)
    assert chain[-1][1] > (28 - 1) ** 2 // 4 + 1

    rows = []
    smallest = []
    minima = dict(chain)
    for order, min_edges in reversed(chain[1:]):
        for left in range((order + 1) // 2, 17):
            right = order - left
            defect = left * right - min_edges
            assert defect >= 0
            row = {"order": order, "parts": [left, right], "edge_floor": min_edges, "defect_cap": defect}
            if order == 28:
                # Relabel each of the two endpoint types, in both orientations.
                orientation_counts = []
                for a, b in sorted({(left, right), (right, left)}):
                    counts = {}
                    for length in (5, 6, 7, 8, 9):
                        family = previous["even_paths" if length % 2 == 0 else "odd_paths"](a, b, length // 2)
                        previous["check_disjoint_paths"](family, a, length)
                        assert family[0][0] == 0
                        assert family[0][-1] == (a if length % 2 else 1)
                        assert len(family) > defect
                        counts[length] = len(family)
                    orientation_counts.append({"parts": [a, b], "paths_per_pair": counts})
                row["edge_disjoint_path_families"] = orientation_counts
                # Two attachments on one side give a 29-vertex core excluded previously.
                # Otherwise each of the 13 exterior vertices adds at most one attachment.
                cap = left * right + (41 - order) + extremal(41 - order)
                assert cap < 274
                row["edge_cap_without_a_two_attachment_vertex"] = cap
                smallest.append(cap)
            else:
                bad = defect // 4
                deletion_degree = bad + 1
                good_per_side = right - bad
                assert good_per_side - 1 >= 4  # Reserve the endpoint on the opposite side.
                assert good_per_side - 3 - 2 >= 1  # Choose the last good neighbour on an odd path.
                assert right - 6 - 2 >= 5  # Common neighbours after excluding two endpoints.
                after_deletion = min_edges - deletion_degree
                assert after_deletion >= minima[order - 1]
                row.update({"bad_vertices_per_side_cap": bad, "good_vertices_per_side_floor": good_per_side,
                            "delete_if_degree_at_most": deletion_degree, "edge_floor_after_deletion": after_deletion,
                            "minimum_degree_for_all_prescribed_paths": deletion_degree + 1})
            rows.append(row)

    assert len(rows) == 9
    assert max(smallest) == 260
    return {"schema_version": "episteme.research.erdos-556-c11-block33.v1", "peeling": chain,
            "bipartite_transition_profiles": rows, "order_28_edge_cap_in_residual_case": max(smallest),
            "excluded_largest_block_order": 33, "remaining_largest_block_orders": list(range(34, 42))}


def main():
    previous = run_path(str(Path(__file__).with_name("verify-dense-block.py")))
    print(json.dumps(transition_checks(previous), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

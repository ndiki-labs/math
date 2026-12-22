#!/usr/bin/env python3
"""Check the bipartite transitions for the order-36 block in the C11 reduction."""

import json
from pathlib import Path
from runpy import run_path


def transition_checks(previous, extensions):
    block_order = 36
    chain = previous["peeling"]()[block_order]
    extremal = previous["extremal"]
    assert chain == [[36, 259], [35, 247], [34, 235], [33, 224], [32, 213], [31, 202], [30, 192],
                     [29, 182], [28, 172], [27, 163], [26, 154], [25, 145], [24, 137]]
    block_floor = 274 - extremal(42 - block_order)
    assert chain[0][1] == block_floor
    assert all(edges > 5 * (order - 1) for order, edges in chain)
    assert chain[-1][1] > (24 - 1) ** 2 // 4 + 1
    assert 33 > 2 * 16

    rows = []
    edge_caps = {order: 0 for order in range(24, 29)}
    minima = dict(chain)
    for order in range(24, 33):
        minimum = minima[order]
        for a in range((order + 1) // 2, 17):
            c = order - a
            defect = a * c - minimum
            if defect < 0:
                continue
            missing_limit = 2 if c == 10 else 3
            bad_per_side = defect // (missing_limit + 1)
            good_per_side = c - bad_per_side
            common_floor = c - 2 * missing_limit - 2
            deletion_degree = bad_per_side + 1
            assert good_per_side - 1 >= 4
            assert good_per_side - missing_limit - 2 >= 1
            assert common_floor >= 3
            row = {"order": order, "parts": [a, c], "edge_floor": minimum, "defect_cap": defect,
                   "good_vertex_missing_neighbour_limit": missing_limit, "good_vertices_per_side_floor": good_per_side,
                   "common_neighbours_after_excluding_two_floor": common_floor,
                   "minimum_degree_for_paths": deletion_degree + 1}
            if order == 24:
                minimum_degree = c - defect
                assert minimum_degree >= deletion_degree + 1
                row["minimum_degree_from_defect_alone"] = minimum_degree
            else:
                after_deletion = minimum - deletion_degree
                assert after_deletion >= minima[order - 1]
                row.update({"delete_if_degree_at_most": deletion_degree,
                            "edge_floor_after_deletion": after_deletion})

            if order <= 28:
                outside = block_order - order
                needed = 29 - order
                cut_cap = outside + (needed - 1) * (a - 1)
                cap = a * c + cut_cap + extremal(outside)
                assert cap < block_floor
                row.update({"vertices_needed_for_core_extension": needed, "complement_inside_block_order": outside,
                            "complement_inside_block_edge_cap": extremal(outside),
                            "attachment_cap_without_extension": cut_cap, "block_edge_cap_without_extension": cap})
                edge_caps[order] = max(edge_caps[order], cap)
            rows.append(row)

    assert len(rows) == 22
    assert edge_caps == {24: 252, 25: 250, 26: 249, 27: 240, 28: 232}
    return {"schema_version": "episteme.research.erdos-556-c11-block36.v1", "peeling": chain,
            "core_extension_routes": extensions["check_extension_routes"](), "bipartite_transition_profiles": rows,
            "block_edge_caps_when_extension_fails": edge_caps, "excluded_largest_block_order": block_order,
            "remaining_largest_block_orders": list(range(37, 42))}


def main():
    directory = Path(__file__).parent
    previous = run_path(str(directory / "verify-dense-block.py"))
    extensions = run_path(str(directory / "verify-block34.py"))
    print(json.dumps(transition_checks(previous, extensions), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

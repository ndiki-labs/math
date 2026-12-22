#!/usr/bin/env python3
"""Check the bipartite transitions for the order-35 block in the C11 reduction."""

import json
from pathlib import Path
from runpy import run_path


def complete_core_paths(previous, left, right):
    orientations = []
    for a, b in sorted({(left, right), (right, left)}):
        counts = {}
        for k in (2, 3, 4):
            even = [0, *[x for i in range(k - 1) for x in (a + i, 2 + i)], a + k - 1, 1]
            odd = [0, *[x for i in range(k) for x in (a + 1 + i, 1 + i)], a]
            assert max(even + odd) < a + b
            previous["check_disjoint_paths"]([even], a, 2 * k)
            previous["check_disjoint_paths"]([odd], a, 2 * k + 1)
            counts.update({2 * k: 1, 2 * k + 1: 1})
        orientations.append({"parts": [a, b], "paths_per_pair": counts})
    return orientations


def transition_checks(previous, extensions):
    chain = previous["peeling"]()[35]
    extremal = previous["extremal"]
    assert chain == [[35, 253], [34, 241], [33, 230], [32, 219], [31, 208], [30, 198],
                     [29, 188], [28, 178], [27, 169], [26, 160]]
    assert chain[0][1] == 274 - extremal(7)
    assert all(edges > 5 * (order - 1) for order, edges in chain)
    assert chain[-1][1] > (26 - 1) ** 2 // 4 + 1
    assert 33 > 2 * 16

    rows = []
    edge_caps = {26: 0, 27: 0, 28: 0}
    minima = dict(chain)
    for order in range(26, 33):
        minimum = minima[order]
        for left in range((order + 1) // 2, 17):
            right = order - left
            defect = left * right - minimum
            assert defect >= 0
            row = {"order": order, "parts": [left, right], "edge_floor": minimum, "defect_cap": defect}
            if order == 26:
                families = (extensions["check_path_families"](previous, left, right, defect) if defect
                            else complete_core_paths(previous, left, right))
                row["edge_disjoint_path_families"] = families
            else:
                bad_per_side = defect // 4
                deletion_degree = bad_per_side + 1
                near_complete_vertices = right - bad_per_side
                assert near_complete_vertices - 1 >= 4
                assert near_complete_vertices - 3 - 2 >= 1
                assert right - 6 - 2 >= 3
                assert minimum - deletion_degree >= minima[order - 1]
                row.update({"bad_vertices_per_side_cap": bad_per_side,
                            "good_vertices_per_side_floor": near_complete_vertices,
                            "delete_if_degree_at_most": deletion_degree,
                            "edge_floor_after_deletion": minimum - deletion_degree,
                            "minimum_degree_for_paths": deletion_degree + 1})

            if order <= 28:
                outside = 41 - order
                needed = 29 - order
                cut_cap = outside + (needed - 1) * (left - 1)
                cap = left * right + cut_cap + extremal(outside)
                assert cap < 274
                row["vertices_needed_for_core_extension"] = needed
                row["edge_cap_without_enough_vertices_with_two_attachments"] = cap
                edge_caps[order] = max(edge_caps[order], cap)
            rows.append(row)

    assert len(rows) == 16
    assert edge_caps == {26: 269, 27: 264, 28: 260}
    return {"schema_version": "episteme.research.erdos-556-c11-block35.v1", "peeling": chain,
            "core_extension_routes": extensions["check_extension_routes"](), "bipartite_transition_profiles": rows,
            "edge_caps_when_extension_fails": edge_caps, "excluded_largest_block_order": 35,
            "remaining_largest_block_orders": list(range(36, 42))}


def main():
    directory = Path(__file__).parent
    previous = run_path(str(directory / "verify-dense-block.py"))
    extensions = run_path(str(directory / "verify-block34.py"))
    print(json.dumps(transition_checks(previous, extensions), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

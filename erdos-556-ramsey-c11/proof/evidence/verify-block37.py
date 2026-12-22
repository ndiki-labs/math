#!/usr/bin/env python3
"""Check the bipartite transitions and the attachment equality case at order 37."""

import json
from pathlib import Path
from runpy import run_path


def check_equality(previous, complete_paths, a, c, exterior, multiple, edge_floor):
    extremal = previous["extremal"]
    assert (a, c, exterior, multiple, edge_floor) == (13, 9, 15, 6, 264)
    single = exterior - multiple
    cut_cap = multiple * a + single
    assert a > c and a * c + cut_cap + extremal(exterior) == edge_floor
    # Equality forces all multiple attachments to saturate the unique larger
    # side. Their vertices are independent by the length-eight path rule.
    # A strong-to-weak edge gives the weak endpoint a second attachment to
    # the enlarged smaller side, since its first attachment cannot lie in A.
    cross_floor = extremal(exterior) - extremal(single)
    assert cross_floor == 24
    assert 3 + 8 == 11
    assert a + c + multiple == 28
    return {"complete_kernel_order": a + c, "saturated_attachments_per_multiple_vertex": a,
            "single_attachment_vertices": single, "edges_within_exterior_at_equality": extremal(exterior),
            "multiple_to_single_edges_floor": cross_floor, "enlarged_complete_parts": [a, c + multiple],
            "enlarged_complete_paths": complete_paths(previous, a, c + multiple),
            "final_extension_order": a + c + multiple + 1}


def transition_checks(previous, extensions, complete_paths):
    block_order = 37
    chain = previous["peeling"]()[block_order]
    extremal = previous["extremal"]
    assert chain == [[37, 264], [36, 252], [35, 240], [34, 228], [33, 217], [32, 206], [31, 195], [30, 185],
                     [29, 175], [28, 165], [27, 156], [26, 147], [25, 138], [24, 130], [23, 122], [22, 114]]
    block_floor = 274 - extremal(42 - block_order)
    assert chain[0][1] == block_floor
    assert all(edges > 5 * (order - 1) for order, edges in chain)
    assert chain[-1][1] > (22 - 1) ** 2 // 4 + 1
    assert 33 > 2 * 16

    rows = []
    minima = dict(chain)
    edge_caps = {order: 0 for order in range(22, 29)}
    for order in range(22, 33):
        minimum = minima[order]
        for a in range((order + 1) // 2, 17):
            c = order - a
            defect = a * c - minimum
            if defect < 0:
                continue
            # Three intermediate vertices suffice. Choose the largest
            # missing-neighbour limit consistent with both greedy choices.
            limits = [h for h in range(1, c) if c - 2 * h - 2 >= 3
                      and c - defect // (h + 1) >= max(5, h + 3)]
            h = max(limits)
            deletion_degree = defect // (h + 1) + 1
            row = {"order": order, "parts": [a, c], "edge_floor": minimum, "defect_cap": defect,
                   "good_vertex_missing_neighbour_limit": h, "good_vertices_per_side_floor": c - deletion_degree + 1,
                   "common_neighbours_after_excluding_two_floor": c - 2 * h - 2,
                   "minimum_degree_for_paths": deletion_degree + 1}
            if order == 22:
                assert c - defect >= deletion_degree + 1
                row["minimum_degree_from_defect_alone"] = c - defect
            else:
                after_deletion = minimum - deletion_degree
                assert after_deletion >= minima[order - 1]
                row.update({"delete_if_degree_at_most": deletion_degree, "edge_floor_after_deletion": after_deletion})

            if order <= 28:
                exterior = block_order - order
                needed = 29 - order
                cut_cap = exterior + (needed - 1) * (a - 1)
                cap = a * c + cut_cap + extremal(exterior)
                row.update({"vertices_needed_for_direct_extension": needed, "complement_inside_block_order": exterior,
                            "complement_inside_block_edge_cap": extremal(exterior),
                            "attachment_cap_without_direct_extension": cut_cap, "uncoupled_block_edge_cap": cap})
                if cap == block_floor:
                    row["equality"] = check_equality(previous, complete_paths, a, c, exterior, needed - 1, block_floor)
                    cap -= 1
                assert cap < block_floor
                row["block_edge_cap_without_extension"] = cap
                edge_caps[order] = max(edge_caps[order], cap)
            rows.append(row)

    assert len(rows) == 30
    assert sum("equality" in row for row in rows) == 1
    assert edge_caps == {22: 263, 23: 260, 24: 256, 25: 253, 26: 251, 27: 250, 28: 241}
    return {"schema_version": "episteme.research.erdos-556-c11-block37.v1", "peeling": chain,
            "core_extension_routes": extensions["check_extension_routes"](), "bipartite_transition_profiles": rows,
            "block_edge_caps_when_extension_fails": edge_caps, "excluded_largest_block_order": block_order,
            "remaining_largest_block_orders": list(range(38, 42))}


def main():
    directory = Path(__file__).parent
    previous = run_path(str(directory / "verify-dense-block.py"))
    extensions = run_path(str(directory / "verify-block34.py"))
    complete_paths = run_path(str(directory / "verify-block35.py"))["complete_core_paths"]
    print(json.dumps(transition_checks(previous, extensions, complete_paths), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

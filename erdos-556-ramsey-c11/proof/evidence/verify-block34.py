#!/usr/bin/env python3
"""Check bipartite transitions and core extensions for the order-34 block."""

from itertools import combinations, product
import json
from pathlib import Path
from runpy import run_path


CORE_EVEN = (6, 8)
CORE_ODD = (7, 9)


def check_extension_routes():
    # Relabel a side by a subset of 16 indices. Two chosen neighbours suffice
    # to avoid the old endpoint or select distinct attachments for new endpoints.
    sites = tuple(range(16))
    pairs = list(combinations(sites, 2))
    assert all(any(site != endpoint for site in pair) for pair, endpoint in product(pairs, sites))
    assert all(any(u != v for u, v in product(first, second)) for first, second in product(pairs, repeat=2))
    routes = {
        "old_new_same_side": [length - 1 for length in CORE_EVEN],
        "old_new_opposite_sides": [length - 1 for length in CORE_ODD],
        "new_new_same_side": [length - 2 for length in CORE_EVEN],
        "new_new_opposite_sides": [length - 2 for length in CORE_ODD],
    }
    assert routes == {"old_new_same_side": [5, 7], "old_new_opposite_sides": [6, 8],
                      "new_new_same_side": [4, 6], "new_new_opposite_sides": [5, 7]}
    assert 2 + max(CORE_ODD) == 11
    assert 3 + max(CORE_EVEN) == 11
    return routes


def check_path_families(previous, left, right, defect):
    orientations = []
    for a, b in sorted({(left, right), (right, left)}):
        counts = {}
        for length in (4, 5, 6, 7, 8, 9):
            generator = previous["even_paths" if length % 2 == 0 else "odd_paths"]
            family = generator(a, b, length // 2)
            previous["check_disjoint_paths"](family, a, length)
            assert family[0][0] == 0 and family[0][-1] == (a if length % 2 else 1)
            assert len(family) > defect
            counts[length] = len(family)
        orientations.append({"parts": [a, b], "paths_per_pair": counts})
    return orientations


def transition_checks(previous):
    chain = previous["peeling"]()[34]
    extremal = previous["extremal"]
    assert chain == [[34, 246], [33, 235], [32, 224], [31, 213], [30, 203], [29, 193], [28, 183], [27, 174]]
    assert chain[0][1] == 274 - extremal(8)
    assert all(edges > 5 * (order - 1) for order, edges in chain)
    assert chain[-1][1] > (27 - 1) ** 2 // 4 + 1
    assert 33 > 2 * 16

    rows = []
    edge_caps = {27: 0, 28: 0}
    minima = dict(chain)
    for order in range(27, 33):
        minimum = minima[order]
        for left in range((order + 1) // 2, 17):
            right = order - left
            defect = left * right - minimum
            assert defect >= 0
            row = {"order": order, "parts": [left, right], "edge_floor": minimum, "defect_cap": defect}
            if order == 27:
                row["edge_disjoint_path_families"] = check_path_families(previous, left, right, defect)
            else:
                bad_per_side = defect // 4
                deletion_degree = bad_per_side + 1
                good_per_side = right - bad_per_side
                assert good_per_side - 1 >= 4
                assert good_per_side - 3 - 2 >= 1
                assert right - 6 - 2 >= 4
                assert minimum - deletion_degree >= minima[order - 1]
                row.update({"bad_vertices_per_side_cap": bad_per_side, "good_vertices_per_side_floor": good_per_side,
                            "delete_if_degree_at_most": deletion_degree,
                            "edge_floor_after_deletion": minimum - deletion_degree,
                            "minimum_degree_for_paths": deletion_degree + 1,
                            "required_opposite_side_lengths": [5, 7, 9] if order == 28 else [7, 9]})

            if order <= 28:
                outside = 41 - order
                # Fewer than 29-order vertices with two attachments. Each other
                # vertex contributes at most one attachment to the original core.
                multiple_attachments = 28 - order
                cut_cap = left * multiple_attachments + (outside - multiple_attachments)
                edge_cap = left * right + cut_cap + extremal(outside)
                assert edge_cap < 274
                row["edge_cap_without_enough_vertices_with_two_attachments"] = edge_cap
                edge_caps[order] = max(edge_caps[order], edge_cap)
            rows.append(row)

    assert len(rows) == 12
    assert edge_caps == {27: 264, 28: 260}
    return {"schema_version": "episteme.research.erdos-556-c11-block34.v1", "peeling": chain,
            "core_extension_routes": check_extension_routes(), "bipartite_transition_profiles": rows,
            "edge_caps_when_extension_fails": edge_caps, "excluded_largest_block_order": 34,
            "remaining_largest_block_orders": list(range(35, 42))}


def main():
    previous = run_path(str(Path(__file__).with_name("verify-dense-block.py")))
    print(json.dumps(transition_checks(previous), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

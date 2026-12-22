#!/usr/bin/env python3
"""Check first-transition reinsertion and the bipartite-core exclusion at block order 38."""

import json
from pathlib import Path
from runpy import run_path


def check_reinsertion_at_23(peeling):
    parent = peeling[24]
    degree_cap = (24 + 1) // 3
    assert parent["edge_floor"] == 121 > parent["short_circumference_cap"] == 105
    assert degree_cap == 8 and 121 - degree_cap == peeling[23]["edge_floor"] == 113
    rows = []
    for a in range(12, 17):
        c = 23 - a
        for degree in range(2, degree_cap + 1):
            minimum = parent["edge_floor"] - degree
            defect = a * c - minimum
            if defect < 0:
                continue
            min_degree = max(degree - 1, c - defect)
            # If all k-1 neighbours away from the other endpoint miss at
            # least h+1 edges each, the defect is at least c+h*k-(h+1).
            limits = [h for h in range(1, c) if min_degree >= 2 and defect < c + h * min_degree - (h + 1)
                      and c - defect // (h + 1) >= max(5, h + 3) and a - 2 * h - 2 >= 3]
            rows.append({"parts": [a, c], "removed_minimum_degree": degree, "edge_floor": minimum,
                         "defect_cap": defect, "inherited_minimum_degree": min_degree,
                         "missing_neighbour_limits_for_reinsertion": limits})
    unresolved = [[*row["parts"], row["removed_minimum_degree"]] for row in rows
                  if not row["missing_neighbour_limits_for_reinsertion"]]
    assert len(rows) == 28 and unresolved == [[12, 11, 2], [12, 11, 3], [13, 10, 2]]
    return {"profiles": rows, "automatic_reinsertion_degrees": [0, 1],
            "profiles_closed_by_reinsertion": len(rows) - len(unresolved),
            "profiles_closed_by_eight_core": unresolved}


def check_eight_core(peeling, previous, extensions):
    block_order = 38
    extremal = previous["extremal"]
    block_floor = 274 - extremal(42 - block_order)
    assert peeling[38]["edge_floor"] == block_floor == 268
    floors = {m: peeling[m]["edge_floor"] if m >= 23 else 113 - 7 * (23 - m) for m in range(16, 33)}
    assert all(floors[m] - 7 >= floors[m - 1] for m in range(17, 33))
    assert floors[16] == 16 * 16 // 4 == 8 * 8
    core_profiles = []
    extension_profiles = []
    edge_caps = {m: 0 for m in range(16, 29)}
    for m, floor in floors.items():
        for a in range((m + 1) // 2, min(16, m - 8) + 1):
            c = m - a
            assert 8 <= c <= a <= 16
            if a * c >= floor:
                oriented = []
                for size, opposite in sorted({(a, c), (c, a)}):
                    threshold = max(opposite - 5, (opposite + 6) // 2)
                    cap_with_four = 4 * opposite + (size - 4) * (threshold - 1)
                    assert floor > cap_with_four
                    endpoint_common = 8 + threshold - opposite - 1
                    interior_common = 2 * threshold - opposite - 1
                    assert endpoint_common >= 2 and interior_common >= 4
                    oriented.append({"side_order": size, "high_degree_threshold": threshold,
                                     "edge_cap_with_at_most_four_high_vertices": cap_with_four,
                                     "endpoint_common_neighbours_after_exclusion": endpoint_common,
                                     "interior_common_neighbours_after_exclusion": interior_common})
                if m <= 22:
                    assert 16 - a >= 2
                core_profiles.append({"order": m, "parts": [a, c], "edge_floor": floor,
                                      "path_profiles_per_side": oriented})

            if m <= 28:
                target = 23 if m <= 22 else 29
                outside = block_order - m
                needed = target - m
                cap = a * c + outside + (needed - 1) * (a - 1) + extremal(outside)
                assert cap < block_floor
                edge_caps[m] = max(edge_caps[m], cap)
                extension_profiles.append({"parts": [a, c], "order": m, "target_order": target,
                                           "multiple_attachments_needed": needed, "edge_cap_without_extension": cap})

    assert len(core_profiles) == 45 and len(extension_profiles) == 39
    assert edge_caps == {16: 249, 17: 243, 18: 236, 19: 227, 20: 218, 21: 210, 22: 203,
                         23: 266, 24: 261, 25: 257, 26: 254, 27: 252, 28: 251}
    # A path with one new endpoint uses one attachment edge, and a path
    # with two new endpoints uses two. The smaller starting cores have
    # lengths two and three as well, so the first extension retains 4–9.
    first_extension_interior_lengths = {length: [length - 1, length - 2] for length in range(4, 10)}
    assert min(lengths[1] for lengths in first_extension_interior_lengths.values()) == 2
    return {"bipartite_retained_edge_floors": floors, "minimum_degree": 8, "path_profiles": core_profiles,
            "extension_profiles": extension_profiles, "edge_caps_when_extension_fails": edge_caps,
            "first_extension_interior_lengths": first_extension_interior_lengths,
            "second_extension_routes": extensions["check_extension_routes"]()}


def main():
    directory = Path(__file__).parent
    previous = run_path(str(directory / "verify-dense-block.py"))
    peeling = run_path(str(directory / "verify-block38.py"))["peeling_checks"](previous)
    extensions = run_path(str(directory / "verify-block34.py"))
    previous_certificate = json.loads((directory / "block38-transition22-certificate.json").read_bytes())
    remaining = previous_certificate["remaining_first_bipartite_transition_orders"]
    assert remaining == list(range(23, 33))
    assert previous_certificate["remaining_largest_block_orders"] == list(range(38, 42))
    budgets = {row["order"]: row for row in peeling["peeling"]}
    result = {"schema_version": "episteme.research.erdos-556-c11-block38-closure.v1",
              "reinsertion_at_order_23": check_reinsertion_at_23(budgets),
              "bipartite_eight_core": check_eight_core(budgets, previous, extensions),
              "excluded_first_bipartite_transition_orders": remaining,
              "remaining_first_bipartite_transition_orders": [],
              "excluded_largest_block_order": 38, "remaining_largest_block_orders": [39, 40, 41]}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

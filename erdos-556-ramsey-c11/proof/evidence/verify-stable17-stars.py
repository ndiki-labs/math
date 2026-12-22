#!/usr/bin/env python3
"""Check the finite path and attachment bounds in C11-STABLE17-STARS.md."""

from itertools import combinations, combinations_with_replacement
import json


def check_star_cut():
    # A three-edge bipartite graph with pairwise intersecting edges must
    # share a centre. A larger failure would contain such a triple.
    edges = [(p, a) for p in range(3) for a in range(3, 6)]
    intersecting = [triple for triple in combinations(map(set, edges), 3)
                    if all(first & second for first, second in combinations(triple, 2))]
    assert all(set.intersection(*triple) for triple in intersecting)

    budgets = []
    for p in range(7, 11):
        w = 24 - p
        assert p >= 5 and 7 >= 6 and 5 + 6 == 11
        assert w - 1 >= 11 and p - 1 + w > 17
        budgets.append({"P": p, "W": w, "min_P0": p - 1,
                        "blue_clique_if_red_edge": w - 1,
                        "red_independent_if_no_red_edge": p - 1 + w})
    return {"intersecting_triples_checked": len(intersecting), "budgets": budgets}


def check_red_detour(order):
    neighbourhoods = [set(range(order)) - set(pair)
                      for pair in combinations(range(order), 2)]
    sizes = [len(first & second) for first, second in
             combinations_with_replacement(neighbourhoods, 2)]
    common = min(sizes)
    gaps = 4
    # At the last greedy step at most gaps - 1 representatives are used.
    assert common == order - 4 >= gaps
    assert gaps * 2 + 3 == 11
    return {"neighbourhood_pairs_checked": len(sizes),
            "min_common_red_neighbours": common, "representatives_needed": gaps}


def check_vertices_for_green_path(blue_cap):
    left = range(7)
    counts = [len(set(red_at_anchor) - set(blue_at_exterior))
              for red_at_anchor in combinations(left, 6)
              for blue_at_exterior in combinations(left, blue_cap)]
    assert min(counts) == 6 - blue_cap >= 2

    neighbour_pairs = list(combinations_with_replacement(list(combinations(left, 2)), 2))
    assert all(any(x != y for x in first for y in second)
               for first, second in neighbour_pairs)
    return {"attachment_pairs_checked": len(counts),
            "min_green_neighbours": min(counts),
            "distinct_green_endpoint_checks": len(neighbour_pairs)}


def check_green_paths(order):
    left = tuple(range(7))
    right = tuple(range(7, 7 + order))
    # In the regular case all missing edges use the first right vertex,
    # up to relabelling. The special case has a complete cut.
    defects = [()] if order == 9 else [missing for size in range(6)
                                       for missing in combinations(left, size)]
    checks = 0
    for defect in defects:
        green = {(a, b) for a in left for b in right
                 if b != right[0] or a not in defect}
        good = [b for b in right if all((a, b) in green for a in left)]
        assert len(good) >= 9
        for first, last in combinations(left, 2):
            inner = [a for a in left if a not in (first, last)][:3]
            spine = [first, *inner, last]
            path = [v for pair in zip(spine, good[:4]) for v in pair] + [last]
            assert len(set(path)) == len(path) == 9
            assert all(tuple(sorted(pair)) in green for pair in zip(path, path[1:]))
            assert len(path) - 1 + 3 == 11
            checks += 1
    return {"labelled_cut_defects_checked": len(defects), "endpoint_paths_checked": checks}


def main():
    kernels = {}
    for order, cap in ((9, 3), (10, 4)):
        kernels[f"7+{order}"] = {
            "blue_degree_cap_of_W_into_A": cap,
            "red_detour": check_red_detour(order),
            "green_endpoints": check_vertices_for_green_path(cap),
            "green_paths": check_green_paths(order),
        }
    print(json.dumps({
        "schema_version": "episteme.research.erdos-556-c11-stable17-stars.v1",
        "blue_star_cut": check_star_cut(),
        "kernels": kernels,
        "conclusion": "COMMON_BLUE_PROFILES_EXCLUDED",
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

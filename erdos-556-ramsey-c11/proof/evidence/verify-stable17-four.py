#!/usr/bin/env python3
"""Check the exact path budgets and cycles in C11-STABLE17-FOUR.md."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json


CONNECTORS = (24, 25, 26)


def cross_edges(left, right):
    return {frozenset((a, b)) for a, b in product(left, right)}


def clique_edges(vertices):
    return set(map(frozenset, combinations(vertices, 2)))


def check_cycle(cycle, edges):
    assert len(set(cycle)) == len(cycle) == 11, cycle
    assert all(frozenset(edge) in edges for edge in zip(cycle, (*cycle[1:], cycle[0]))), cycle


def three_paths(sizes):
    start = 0
    paths = []
    for size in sizes:
        paths.append(tuple(range(start, start + size)))
        start += size
    return paths


def check_red_closure(paths):
    red = cross_edges([vertex for path in paths for vertex in path], CONNECTORS)
    red.update(frozenset(pair) for path in paths for pair in zip(path, path[1:]))
    cycle = [vertex for path, end in zip(paths, CONNECTORS) for vertex in (*path, end)]
    check_cycle(cycle, red)


def check_independence_budgets():
    red_path_shapes = [sizes for sizes in combinations_with_replacement(range(1, 7), 3)
                       if sum(sizes) == 8]
    for sizes in red_path_shapes:
        check_red_closure(three_paths(sizes))

    rows = []
    for p in range(7, 13):
        w = 24 - p
        lower_bound = 1 if p == 7 else 3 + (p - 6) // 2
        assert w - 1 >= 11 and w + lower_bound >= 18
        rows.append({"P": p, "W": w, "red_independent_in_P_at_least": lower_bound,
                     "red_independent_in_P_and_W_at_least": w + lower_bound})
    return {"red_closure_shapes": red_path_shapes, "budgets": rows}


def check_large_p():
    shapes = [sizes for sizes in combinations_with_replacement(range(1, 6), 3)
              if sum(sizes) <= 7]
    counts = Counter()
    exceptions = []
    for p, sizes in product(range(13, 25), shapes):
        paths = three_paths(sizes)
        endpoints = sorted({x for path in paths for x in (path[0], path[-1])})
        outside = list(range(sum(sizes), p))
        assert len(outside) >= 6
        if sizes[0] == 1:
            if len(outside) + len(endpoints) < 11:
                exceptions.append((p, sizes))
                continue
            blue = clique_edges(outside) | cross_edges(outside, endpoints)
            base = outside[:11]
            extra = endpoints[:11 - len(base)]
            assert len(extra) <= len(base)
            cycle = [x for pair in zip(base, extra) for x in pair] + base[len(extra):]
            check_cycle(cycle, blue)
            counts["blue_clique_outside"] += 1
        else:
            assert sizes[0] == 2 and len(endpoints) == 6
            # On six chosen vertices, every matching of a given size
            # is isomorphic to this initial segment of a perfect matching.
            base = outside[:6]
            pairs = list(zip(base[::2], base[1::2]))
            for size in range(4):
                blue_inside = clique_edges(base) - set(map(frozenset, pairs[:size]))
                first, second = next(pair for pair in combinations(base, 2)
                                     if frozenset(pair) in blue_inside)
                rest = [x for x in base if x not in (first, second)]
                cycle = [first, second, *[x for pair in zip(endpoints, rest) for x in pair], endpoints[4]]
                check_cycle(cycle, blue_inside | cross_edges(base, endpoints))
                counts["blue_complement_of_matching_outside"] += 1
    assert exceptions == [(13, (1, 1, 5))]
    return {"routine_cycle_checks": dict(counts), "exceptions": exceptions}


def check_exception():
    d = tuple(range(5, 13))
    ends = (0, 4)
    interior = (1, 2, 3)
    blue_checks = 0
    for vertex, (first, second) in product(interior, combinations(d, 2)):
        rest = [x for x in d if x not in (first, second)]
        blue = clique_edges(d) | cross_edges(ends, d) | cross_edges((vertex,), (first, second))
        check_cycle([first, vertex, second, ends[0], rest[0], ends[1], *rest[1:]], blue)
        blue_checks += 1

    red_checks = 0
    for missing in product((None, *d), repeat=3):
        neighbours = [set(d) - {excluded} for excluded in missing]
        options = [neighbours[0] & neighbours[1], neighbours[1] & neighbours[2], neighbours[2]]
        assert all(len(s) >= size for s, size in zip(options, (6, 6, 7)))
        chosen = []
        for available in options:
            chosen.append(min(available - set(chosen)))
        path = [x for pair in zip(interior, chosen) for x in pair]
        red = set().union(*(cross_edges((a,), b) for a, b in zip(interior, neighbours)))
        cycle = [*path, CONNECTORS[0], ends[0], CONNECTORS[1], ends[1], CONNECTORS[2]]
        check_cycle(cycle, red | cross_edges((*path, *ends), CONNECTORS))
        red_checks += 1
    return {"blue_cycles_with_two_contacts": blue_checks,
            "red_cycles_with_at_most_one_contact_per_interior_vertex": red_checks}


def main():
    print(json.dumps({
        "schema_version": "episteme.research.erdos-556-c11-stable17-four.v1",
        "assumption": "UNION_OF_BLUE_NEIGHBOURHOODS_IN_A_AT_MOST_FOUR",
        "status": "EXCLUDED",
        "large_W": check_independence_budgets(),
        "small_W": check_large_p(),
        "exception": check_exception(),
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

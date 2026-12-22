#!/usr/bin/env python3
"""Verify the finite red and blue path claims in C11-STABLE17.md."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
import json


def blue_path_has_gaps(left, right, support, common):
    inner = set(range(7)) - {left, right}
    for order in permutations(sorted(inner)):
        path = (left, *order, right)
        gaps = [set(pair) for pair in zip(path, path[1:])]
        first = {i for i, gap in enumerate(gaps) if gap <= common}
        second = {i for i, gap in enumerate(gaps) if gap <= support}
        if any(a != b for a in first for b in second):
            return True
    return False


def verify_blue_paths():
    endpoints = list(combinations(range(7), 2))
    four = frozenset(range(4))
    assert all(blue_path_has_gaps(a, b, four, four) for a, b in endpoints)
    three = frozenset(range(3))
    supports = [frozenset(range(7)), *map(frozenset, combinations(range(7), 6))]
    for support in supports:
        for a, b in endpoints:
            assert blue_path_has_gaps(a, b, support, three), (a, b, support)
    return {
        "common_quadruplet_endpoint_pairs": len(endpoints),
        "common_triplet_and_special_vertex_checks": len(supports) * len(endpoints),
    }


def red_neighbourhood(core_size, label):
    outside = tuple(range(2, 2 + core_size))
    common = tuple(range(2 + core_size, 9))
    if label < len(common):
        return (*outside, common[label])
    missing = outside[label - len(common)]
    return tuple(vertex for vertex in (*outside, *common) if vertex != missing)


def has_red_cycle(core_size, profile):
    adjacency = [0] * 14

    def add(a, b):
        adjacency[a] |= 1 << b
        adjacency[b] |= 1 << a

    add(0, 1)
    for anchor in (0, 1):
        for vertex in (*range(2, 2 + core_size), *range(9, 14)):
            add(anchor, vertex)
    for vertex, label in enumerate(profile, start=9):
        for neighbour in red_neighbourhood(core_size, label):
            add(vertex, neighbour)

    @cache
    def extend(vertex, used, remaining):
        if remaining == 0:
            return bool(adjacency[vertex] & 1)
        available = adjacency[vertex] & ~used
        while available:
            bit = available & -available
            if extend(bit.bit_length() - 1, used | bit, remaining - 1):
                return True
            available ^= bit
        return False

    return extend(0, 1, 10)


def verify_red_cycles():
    results = {}
    for size in (3, 4):
        counts = Counter()
        for profile in combinations_with_replacement(range(7), 5):
            assert has_red_cycle(size, profile), (size, profile)
            counts[sum(label >= 7 - size for label in profile)] += 1
        results[str(size)] = dict(sorted(counts.items()))
    return results


def green_path_exists(adjacency, start, target, length):
    def extend(vertex, used, remaining):
        if remaining == 1:
            return target in adjacency[vertex]
        return any(
            extend(neighbour, used | {neighbour}, remaining - 1)
            for neighbour in adjacency[vertex]
            if neighbour not in used
        )

    return extend(start, {start, target}, length)


def verify_green_cuts():
    counts = Counter()
    for right_size, defect in ((9, "complete"), (10, "left"), (10, "right")):
        left = range(7)
        right = range(7, 7 + right_size)
        adjacency = [[] for _ in range(7 + right_size)]
        for a in left:
            for b in right:
                if defect == "left" and a == 0 and b == 7:
                    continue
                if defect == "right" and b == 7 and a >= 2:
                    continue
                adjacency[a].append(b)
                adjacency[b].append(a)
        for a, b in combinations(range(len(adjacency)), 2):
            length = 9 if a < 7 <= b else 8
            assert green_path_exists(adjacency, a, b, length), (defect, a, b)
            counts[length] += 1
    return dict(sorted(counts.items()))


def verify_hall_and_budgets():
    cases = {
        "red_between_the_anchors_via_B": (2, 5, 5, 5, 2),
        "red_length_six_via_B": (5, 5, 5),
        "red_length_ten_from_P_exception": (2, 5, 5, 5, 5),
        "green_length_eight_via_B": (4, 8, 8, 4),
        "three_distinct_U_vertices_in_collision": (2, 2, 3),
    }
    for sizes in cases.values():
        for order in range(1, len(sizes) + 1):
            assert all(max(subset) >= order for subset in combinations(sizes, order))
    lower_bounds = {}
    for h in range(8):
        if h < 5:
            for anchors_in_H in ([0] if h == 0 else [0, 1] if h == 1 else [2]):
                # Up to seven other strongly green vertices, plus anchors in L.
                # Anchors in W account for the other part of the total two.
                assert 24 - h - 7 - (2 - anchors_in_H) >= 13
            lower_bounds[h] = 24 - h - 7 - (2 - min(h, 2) if h >= 2 else 2)
        else:
            assert 24 - h - 4 >= 13
            lower_bounds[h] = 24 - h - 4
    surviving_sizes = [(p, 24 - p) for p in range(7, 11)]
    assert all(14 <= w <= 17 for _, w in surviving_sizes)
    return {
        "hall_set_sizes": cases,
        "lower_bounds_on_Z_by_size_of_H": lower_bounds,
        "surviving_sizes_of_P_and_W": surviving_sizes,
    }


if __name__ == "__main__":
    print(json.dumps({
        "schema_version": "episteme.research.erdos-556-c11-stable17-anchors.v1",
        "blue_path_checks": verify_blue_paths(),
        "green_cut_checks_by_length": verify_green_cuts(),
        "red_cycles_on_five_low_vertices_by_U_size_and_number_of_missing_U_vertices": verify_red_cycles(),
        "hall_and_budgets": verify_hall_and_budgets(),
    }, indent=2, sort_keys=True))

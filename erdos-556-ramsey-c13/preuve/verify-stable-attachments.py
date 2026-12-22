#!/usr/bin/env python3
"""Check the finite attachment calculations in C11-STABLES.md."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json


def has_path_gaps(neighbourhoods, clique_size):
    pairs = [list(combinations(neighbours, 2)) for neighbours in neighbourhoods]
    degree = [0] * clique_size

    def choose(index, components):
        if index == len(pairs):
            return True
        for a, b in pairs[index]:
            first, second = components[a], components[b]
            if first == second or degree[a] == 2 or degree[b] == 2:
                continue
            joined = [first | second if mask in (first, second) else mask for mask in components]
            degree[a] += 1
            degree[b] += 1
            if choose(index + 1, joined):
                return True
            degree[a] -= 1
            degree[b] -= 1
        return False

    return choose(0, [1 << vertex for vertex in range(clique_size)])


def check_blue_attachments():
    # The union of three 3-subsets occupies at most nine clique vertices.
    labels = range(9)
    triplets = list(combinations(labels, 3))
    distinct_triplets = 0
    common_triplets = 0
    for first, second, third in combinations_with_replacement(triplets, 3):
        possible = has_path_gaps((first, second, third), 9)
        assert possible == (first != third), (first, second, third)
        if possible:
            distinct_triplets += 1
        else:
            common_triplets += 1

    common_triplet = (0, 1, 2)
    pairs = list(combinations(labels, 2))
    incompatible_pairs = 0
    for pair in pairs:
        possible = has_path_gaps((common_triplet, common_triplet, pair), 9)
        assert possible == (not set(pair) <= set(common_triplet)), pair
        incompatible_pairs += possible

    # If none of three unions has size at most three, there are three disjoint pairs.
    small_neighbourhoods = [(), *((i,) for i in labels), *pairs]
    all_disjoint = 0
    for triple in combinations_with_replacement(small_neighbourhoods, 3):
        if all(len(set(a) | set(b)) == 4 for a, b in combinations(triple, 2)):
            assert has_path_gaps(triple, 9), triple
            all_disjoint += 1
    return {
        "distinct_triplet_profiles_with_gaps": distinct_triplets,
        "common_triplet_profiles_without_gaps": common_triplets,
        "pairs_incompatible_with_two_copies_of_common_triplet": incompatible_pairs,
        "disjoint_low_degree_profiles_with_gaps": all_disjoint,
    }


def check_seven_clique_attachments():
    quadruplets = list(combinations(range(7), 4))
    counts = Counter()
    for profile in combinations_with_replacement(quadruplets, 4):
        possible = has_path_gaps(profile, 7)
        assert possible == (profile[0] != profile[-1]), profile
        counts['distinct' if possible else 'common'] += 1

    common = (0, 1, 2, 3)
    incompatible_pairs = 0
    for pair in combinations(range(7), 2):
        possible = has_path_gaps((common, common, common, pair), 7)
        assert possible == (not set(pair) <= set(common)), pair
        incompatible_pairs += possible
    return {
        'distinct_quadruplet_profiles_with_gaps': counts['distinct'],
        'common_quadruplet_profiles_without_gaps': counts['common'],
        'pairs_incompatible_with_three_copies_of_common_quadruplet': incompatible_pairs,
    }


def has_path(adjacency, start, target, length):
    def extend(vertex, remaining, used):
        if remaining == 1:
            return target in adjacency[vertex]
        for neighbour in adjacency[vertex]:
            if neighbour not in used and extend(neighbour, remaining - 1, used | {neighbour}):
                return True
        return False

    return extend(start, length, {start, target})


def check_green_paths():
    counts = Counter()
    for left_size, right_size in combinations_with_replacement((8, 9, 10), 2):
        left = range(left_size)
        right = range(left_size, left_size + right_size)
        for defect in ("none", "left", "right"):
            edges = []
            for a, b in product(left, right):
                if defect == "left" and a == 0 and b >= left_size + 2:
                    continue
                if defect == "right" and b == left_size and a >= 2:
                    continue
                edges.append((a, b))
            adjacency = [[] for _ in range(left_size + right_size)]
            for a, b in edges:
                adjacency[a].append(b)
                adjacency[b].append(a)
            for a, b in combinations(range(left_size + right_size), 2):
                length = 9 if a < left_size <= b else 8
                assert has_path(adjacency, a, b, length), (left_size, right_size, defect, a, b)
                counts[length] += 1
    return dict(sorted(counts.items()))


def check_hall():
    cases = {
        "length_6_in_large_group": (4, 4, 4),
        "length_8_inside_group": (4, 4, 4, 4),
        "length_10_inside_group": (4, 4, 4, 4, 5),
        "length_10_from_unique_w": (3, 4, 4, 4, 5),
        "two_distinct_cross_representatives": (3, 3),
    }
    for sizes in cases.values():
        for order in range(1, len(sizes) + 1):
            assert all(max(subset) >= order for subset in combinations(sizes, order))
    return cases


def deletion_pairs(order, cycle):
    return [
        (a, order - 1 - a)
        for a in range(order - cycle, (order - 1) // 2 + 1)
        if order - 1 - a < cycle
    ]


def check_stability_budgets():
    assert deletion_pairs(18, 11) == [(7, 10), (8, 9)]
    assert deletion_pairs(17, 11) == [(6, 10), (7, 9), (8, 8)]
    for a, b in combinations_with_replacement((8, 9, 10), 2):
        remaining = 41 - a - b - (10 - a) - (10 - b)
        assert remaining == 21
    return {
        "stable_18_pairs_after_deletion": deletion_pairs(18, 11),
        "stable_17_pairs_after_deletion": deletion_pairs(17, 11),
        "exterior_vertices_available": 21,
    }


if __name__ == "__main__":
    result = {
        "schema_version": "episteme.research.erdos-556-c11-stable-attachments.v1",
        "blue_gap_checks": check_blue_attachments(),
        "green_path_endpoint_checks_by_length": check_green_paths(),
        "hall_worst_case_set_sizes": check_hall(),
        "seven_clique_blue_gap_checks": check_seven_clique_attachments(),
        "stability_budgets": check_stability_budgets(),
    }
    print(json.dumps(result, indent=2, ensure_ascii=False, sort_keys=True))

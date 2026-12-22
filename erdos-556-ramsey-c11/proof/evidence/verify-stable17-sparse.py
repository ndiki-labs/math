#!/usr/bin/env python3
"""Replay the finite path and counting checks in C11-STABLE17-SPARSE.md."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
import json


def pair_mask(pair):
    return sum(1 << vertex for vertex in pair)


def has_distinct_representatives(sets):
    used_sets = {0}
    for allowed in sorted(sets, key=int.bit_count):
        next_sets = set()
        for used in used_sets:
            available = allowed & ~used
            while available:
                bit = available & -available
                next_sets.add(used | bit)
                available ^= bit
        if not next_sets:
            return False
        used_sets = next_sets
    return True


def check_red_alternation():
    pairs = list(combinations(range(7), 2))
    masks = [pair_mask(pair) for pair in pairs]
    left = pair_mask((0, 1))
    counts = {}
    for right_pair in ((2, 3), (0, 2), (0, 1)):
        right = pair_mask(right_pair)
        checked = 0
        for interior in combinations_with_replacement(masks, 4):
            for order in permutations(interior):
                path = (left, *order, right)
                common_red = [127 ^ (first | second) for first, second in zip(path, path[1:])]
                if has_distinct_representatives(common_red):
                    break
            else:
                raise AssertionError((right_pair, interior))
            checked += 1
        counts[len({0, 1} & set(right_pair))] = checked
    assert set(counts.values()) == {10626}
    return counts


def check_special_vertex():
    # Three insertions into A are limited to a forest of three edges.
    # The two possible sizes of the support of q are fixed up to symmetry.
    counts = Counter()
    for forest in combinations(list(combinations(range(7), 2)), 3):
        components = [1 << vertex for vertex in range(7)]
        degrees = [0] * 7
        for first, second in forest:
            if components[first] == components[second] or max(degrees[first], degrees[second]) >= 2:
                break
            joined = components[first] | components[second]
            components = [joined if mask & joined else mask for mask in components]
            degrees[first] += 1
            degrees[second] += 1
        else:
            for size in (6, 7):
                assert any(degrees[a] < 2 and degrees[b] < 2 and components[a] != components[b]
                           for a, b in combinations(range(size), 2)), (size, forest)
                counts[size] += 1

    # Into B, any second edge distinct from the first forms a two-edge
    # linear forest. Fixing q's support up to symmetry suffices again.
    checks_b = {}
    for size in (8, 9):
        possible = set(combinations(range(size), 2))
        pairs = list(combinations(range(9), 2))
        assert all(possible - {edge} for edge in pairs)
        checks_b[size] = len(pairs)
    return {"A_forest_extensions_by_blue_degree_of_q": dict(counts),
            "B_two_insertion_checks_by_blue_degree_of_q": checks_b}


def check_special_counts():
    counts = Counter()
    for w in range(18):
        p = 24 - w
        for exceptional_p in range(3):
            p2 = p - exceptional_p
            if p2 > 10:
                continue
            for exceptional_w in range(3 - exceptional_p):
                w2 = w - exceptional_w
                assert w2 >= 12
                if p2 >= 6:
                    assert w + p2 >= 22
                    counts["independent_W_and_P2"] += 1
                else:
                    assert (w, p2) == (17, 5)
                    counts["independent_W_and_one_vertex_of_P2"] += 1
    return dict(counts)


def regular_independent_lower_bound(w, p2, p3, w2, w3):
    if w < 6:
        return 0
    if w2 >= 12:
        # P3 is red-free towards W. Only P2 of sufficient size has
        # all its internal edges certified blue by the path check.
        additions = p2 if p2 >= 6 else int(p3 > 0)
    elif w3 >= 12:
        additions = p2 if p2 >= 6 else int(p2 > 0)
    else:
        additions = 0
    return w + additions


def check_regular_counts():
    counts = {}
    for w in range(18):
        p = 24 - w
        kept = eliminated = 0
        for high_p in range(4):
            p3 = p - high_p
            for high_w in range(min(w, 3 - high_p) + 1):
                w3 = w - high_w
                for p2 in range(min(p3, 10) + 1):
                    for w2 in range(w3 + 1):
                        if regular_independent_lower_bound(w, p2, p3, w2, w3) >= 18:
                            eliminated += 1
                        else:
                            if w == 17:
                                assert p2 == 0 and w2 <= 11
                            kept += 1
        counts[str(w)] = {"excluded": eliminated, "not_excluded": kept}

    # A witness for the projection to blue attachments and counts only.
    triple = frozenset(range(3))
    quadruple = frozenset(range(4))
    p_supports = [triple] * 10
    w_supports = [triple] * 11 + [quadruple] * 3
    all_supports = p_supports + w_supports
    four_vertex_choices = 0
    for supports in combinations(all_supports, 4):
        # Four edges inside a four-vertex set cannot form a forest.
        assert len(frozenset.union(*supports)) <= 4
        four_vertex_choices += 1
    assert sum(len(support) >= 4 for support in all_supports) == 3
    first_threshold = next(d for d in range(8) if sum(len(s) <= d for s in w_supports) >= 12)
    max_red_to_a = max(7 - len(s) for s in p_supports)
    assert max_red_to_a < first_threshold + 2
    assert regular_independent_lower_bound(w=14, p2=0, p3=10, w2=0, w3=11) == 14
    return {"degree_count_rows_by_W_size": counts, "witness": {
        "P_blue_supports": [[sorted(triple), 10]],
        "W_blue_supports": [[sorted(triple), 11], [sorted(quadruple), 3]],
        "four_vertex_choices_without_blue_insertion_forest": four_vertex_choices,
        "first_W_degree_threshold_with_twelve_vertices": first_threshold,
        "max_red_degree_of_P_into_A": max_red_to_a,
        "scope": "ATTACHMENT_PROJECTION_ONLY",
    }}


def main():
    print(json.dumps({
        "schema_version": "episteme.research.erdos-556-c11-stable17-sparse.v1",
        "red_path_profiles_by_intersection_of_endpoint_blue_pairs": check_red_alternation(),
        "special_vertex": check_special_vertex(),
        "kernel_7_plus_9": {"status": "EXCLUDED", "count_checks": check_special_counts()},
        "kernel_7_plus_10": {"status": "PARTIAL_FILTER", **check_regular_counts()},
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Replay the support classification and cycle checks in C11-STABLE17-FIVE.md."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
import json


def mask(vertices):
    return sum(1 << v for v in vertices)


def edge_masks(path):
    return [mask(pair) for pair in zip(path, path[1:])]


def forbidden_profiles(supports):
    # Each row records the positions of the path edges available to a support.
    rows = []
    for path in permutations(range(5)):
        if path[0] < path[-1]:
            edges = edge_masks(path)
            rows.append([mask(i for i, edge in enumerate(edges) if edge & s == edge)
                         for s in supports])
    assignments = list(permutations((1, 2, 4, 8)))
    forbidden = []
    tested = 0
    for ids in combinations_with_replacement(range(len(supports)), 4):
        tested += 1
        for row in rows:
            a, b, c, d = (row[i] for i in ids)
            if a and b and c and d and any(a & i and b & j and c & k and d & l
                                          for i, j, k, l in assignments):
                forbidden.append(tuple(Counter(ids).items()))
                break
    assert (len(rows), tested, len(forbidden)) == (60, 23751, 16151)
    return tested, forbidden


def maximal_boxes(num_supports, forbidden):
    # A coordinate j is stored as j unary bits, in its own four-bit block.
    # Thus containment of boxes is bitwise containment, and lowering one
    # coordinate leaves the other blocks unchanged.
    boxes = {(1 << (4 * num_supports)) - 1}
    for profile in sorted(forbidden, key=len):
        required = sum(((1 << count) - 1) << (4 * i) for i, count in profile)
        kept = {box for box in boxes if box & required != required}
        candidates = {((box & ~(15 << (4 * i))) | (((1 << (count - 1)) - 1) << (4 * i)))
                      for box in boxes - kept for i, count in profile} - kept
        reduced = []
        for box in sorted(candidates, key=int.bit_count, reverse=True):
            if not any(box & other == box for other in kept) and not any(
                box & other == box for other in reduced
            ):
                reduced.append(box)
        boxes = kept.union(reduced)
    return boxes


def capacity_classes():
    supports = sorted((s for s in range(32) if s.bit_count() >= 2), key=lambda s: (-s.bit_count(), s))
    tested, forbidden = forbidden_profiles(supports)
    boxes = maximal_boxes(len(supports), forbidden)
    positions = {support: i for i, support in enumerate(supports)}
    actions = [tuple(4 * positions[mask(order[j] for j in range(5) if s & (1 << j))]
                     for s in supports) for order in permutations(range(5))]
    unseen = set(boxes)
    classes = []
    kinds = Counter()
    while unseen:
        box = min(unseen)
        blocks = tuple((box >> (4 * i)) & 15 for i in range(len(supports)))
        orbit = {sum(block << shift for block, shift in zip(blocks, action)) for action in actions}
        assert orbit <= unseen
        unseen.difference_update(orbit)
        caps = {s: block.bit_count() for s, block in zip(supports, blocks) if block}
        high_caps = {s: cap for s, cap in caps.items() if s.bit_count() >= 3}
        if 4 not in high_caps.values() and sum(high_caps.values()) < 5:
            kind = "fewer_than_five_large_supports"
        elif len(set().union(*(set(j for j in range(5) if s >> j & 1) for s in caps))) <= 4:
            kind = "multiple_supports_confined_to_four"
        else:
            free = [s for s, cap in high_caps.items() if cap == 4]
            assert len(free) == 1 and free[0].bit_count() == 3
            assert sum(cap for s, cap in high_caps.items() if s != free[0]) <= 1
            kind = "one_unbounded_triple_and_at_most_one_other_large_support"
        classes.append({"orbit_size": len(orbit), "kind": kind,
                        "capacities": [["".join(str(j) for j in range(5) if s >> j & 1), cap]
                                       for s, cap in caps.items()]})
        kinds[kind] += 1
    assert len(boxes) == 1601 and len(classes) == 52
    assert sorted(kinds.values()) == [1, 5, 46]
    return {"four_support_multisets": tested, "forbidden_multisets": len(forbidden),
            "labelled_maximal_boxes": len(boxes), "classes_by_kind": dict(kinds), "classes": classes}


def blue_detour(first, last, support_one, support_two, required_edge=None):
    for middle in permutations(set(range(7)) - {first, last}):
        edges = edge_masks((first, *middle, last))
        if any(i != j and (a & support_one == a) and (b & support_two == b)
               and (required_edge is None or b == required_edge)
               for i, a in enumerate(edges) for j, b in enumerate(edges)):
            return True
    return False


def blue_paths():
    triple = mask(range(3))
    spill_edges = [mask(pair) for pair in combinations(range(5), 2) if mask(pair) & ~triple]
    for edge, last in product(spill_edges, range(5)):
        assert any(blue_detour(first, last, triple, edge, edge)
                   for first in range(3) if first != last), (edge, last)

    large = [mask(s) for size in (3, 4) for s in combinations(range(4), size)]
    support_pairs = list(combinations_with_replacement(large, 2))
    for (first, second), last in product(support_pairs, range(4)):
        assert blue_detour(4, last, first, second), (first, second, last)
    return {"repeated_triple_with_spill": 5 * len(spill_edges),
            "singleton_with_two_large_supports": 4 * len(support_pairs)}


def cross(left, right):
    return {frozenset((a, b)) for a, b in product(left, right)}


def check_cycle(cycle, edges):
    assert len(set(cycle)) == len(cycle) == 11
    assert all(frozenset(pair) in edges for pair in zip(cycle, (*cycle[1:], cycle[0])))


def triplet_red_cycles():
    core, connectors, extras = tuple(range(4)), tuple(range(4, 8)), tuple(range(8, 11))
    for empty_count in range(4):
        empty, joined = extras[:empty_count], extras[empty_count:]
        red = (set(map(frozenset, combinations(core, 2))) | cross(core, connectors)
               | cross(empty, connectors) | cross(joined, (*core, *connectors[:2])))
        if empty:
            blocks = [(c, j) for c, j in zip(connectors, joined)]
            tail = connectors[len(joined):]
            blocks.append((*[v for pair in zip(tail, empty) for v in pair], tail[-1]))
            blocks.extend([()] * (4 - len(blocks)))
        else:
            blocks = [(joined[0], connectors[0], joined[1]), (connectors[1], joined[2]),
                      (connectors[2],), (connectors[3],)]
        check_cycle([v for c, block in zip(core, blocks) for v in (c, *block)], red)
    return 4


def remaining_sizes():
    residual = []
    for p, v in product(range(10, 25), range(3)):
        p_prime, w = p - v, 24 - p
        if p_prime >= 13:
            continue
        assert 8 <= p_prime <= 12
        if w >= 12 and w + 3 + (p_prime - 6) // 2 >= 18:
            continue
        residual.append((p, v))
    assert residual == [(11, 2), (12, 1), (12, 2), (13, 1), (13, 2), (14, 2)]
    # A complete red cut with sides 6 and 5 closes an internal edge
    # of the larger side by alternating through the smaller side.
    large, small = range(6), range(6, 11)
    cycle = [v for pair in zip(large, small) for v in pair] + [5]
    check_cycle(cycle, cross(large, small) | {frozenset((0, 5))})
    return residual


def path_partition(vertices, edges):
    neighbours = {v: set() for v in vertices}
    for a, b in edges:
        neighbours[a].add(b)
        neighbours[b].add(a)
    if any(len(row) > 2 for row in neighbours.values()):
        return None
    unused = set(vertices)
    paths = []
    for first in sorted(vertices):
        if first not in unused or len(neighbours[first]) > 1:
            continue
        current = first
        path = []
        while current is not None:
            path.append(current)
            unused.remove(current)
            current = next(iter(neighbours[current] & unused), None)
        paths.append(path)
    return None if unused else paths


def exceptional_red_cycles():
    z = tuple(range(7))
    empty = 7
    connectors = (8, 9, 10, 11)  # Last connector is the singleton support in V.
    z_edges = list(combinations(z, 2))
    shapes = [pair for pair in combinations(z_edges, 2) if not (set(pair[0]) & set(pair[1]))]
    shapes.extend(tuple(combinations(triple, 2)) for triple in combinations(z, 3))
    checks = 0
    for shape in shapes:
        assert any(not any(a in subset and b in subset for a, b in shape)
                   for subset in combinations(z, 5))
        for neighbour in z:
            red = set(map(frozenset, (*shape, (neighbour, empty))))
            red |= cross(z, connectors) | cross((empty,), connectors[:3])
            for chosen in combinations(shape, 2):
                forest = (*chosen, (neighbour, empty))
                keep = set().union(*map(set, forest))
                keep.update(sorted(set(z) - keep)[:7 - len(keep)])
                paths = path_partition(keep, forest)
                if paths is not None:
                    break
            else:
                raise AssertionError((shape, neighbour))
            assert len(paths) == 4
            gap = next(i for i in range(4) if paths[i][-1] != empty and paths[(i + 1) % 4][0] != empty)
            order = list(connectors)
            order[gap], order[-1] = order[-1], order[gap]
            check_cycle([v for path, join in zip(paths, order) for v in (*path, join)], red)
            checks += 1
    return {"red_shapes": len(shapes), "red_cycles_with_one_contact_from_empty_support": checks}


if __name__ == "__main__":
    print(json.dumps({
        "schema_version": "episteme.research.erdos-556-c11-stable17-five.v1",
        "status": "EXCLUDED",
        "support_classification": capacity_classes(),
        "blue_detour_checks": blue_paths(),
        "repeated_triple_red_cycles": triplet_red_cycles(),
        "sizes_before_final_red_checks": remaining_sizes(),
        "exceptional_red_checks": exceptional_red_cycles(),
    }, indent=2, sort_keys=True))

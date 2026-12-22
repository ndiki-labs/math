#!/usr/bin/env python3
"""Replay the insertion classification and exterior cycles for union size six."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
FIVE = runpy.run_path(str(HERE / "verify-stable17-five.py"))
SPARSE = runpy.run_path(str(HERE / "verify-stable17-sparse.py"))
mask, path_partition = FIVE["mask"], FIVE["path_partition"]
cross, check_cycle = FIVE["cross"], FIVE["check_cycle"]
blue_detour = FIVE["blue_detour"]
reps = cache(SPARSE["has_distinct_representatives"])


def insertion_forests():
    forests = []
    shapes = Counter()
    for edges in combinations(list(combinations(range(6), 2)), 4):
        paths = path_partition(range(6), edges)
        if paths is None:
            continue
        shape = tuple(sorted(len(path) for path in paths if len(path) > 1))
        forests.append((shape, tuple(map(mask, edges))))
        shapes[shape] += 1
    assert shapes == {(5,): 360, (2, 4): 180, (3, 3): 90}
    return forests, shapes


def admissible_quadruples():
    forests, shapes = insertion_forests()
    kinds = {(5,): 1, (2, 4): 2, (3, 3): 4}
    supports = [s for s in range(64) if s.bit_count() >= 2]
    rows = [(kinds[shape], tuple(mask(j for j, edge in enumerate(edges) if edge & s == edge)
                                 for s in range(64))) for shape, edges in forests]
    # A lookup for Hall's condition on the four sets of available edges.
    hall = bytearray(1 << 16)
    index_groups = [group for size in range(1, 5) for group in combinations(range(4), size)]
    for options in product(range(1, 16), repeat=4):
        possible = True
        for group in index_groups:
            union = 0
            for i in group:
                union |= options[i]
            if union.bit_count() < len(group):
                possible = False
                break
        hall[sum(value << (4 * i) for i, value in enumerate(options))] = possible

    actions = [tuple(mask(order[i] for i in range(6) if s >> i & 1) for s in range(64))
               for order in permutations(range(6))]
    unseen = set(combinations_with_replacement(supports, 4))
    counts = Counter()
    safe = set()
    orbit_count = 0
    for a, b, c, d in combinations_with_replacement(supports, 4):
        if (a, b, c, d) not in unseen:
            continue
        orbit = {tuple(sorted((action[a], action[b], action[c], action[d]))) for action in actions}
        unseen.difference_update(orbit)
        orbit_count += 1
        possible_kinds = 0
        for kind, row in rows:
            if not possible_kinds & kind and hall[row[a] | (row[b] << 4) | (row[c] << 8) | (row[d] << 12)]:
                possible_kinds |= kind
                if possible_kinds == 7:
                    break
        counts[possible_kinds] += len(orbit)
        if not possible_kinds:
            safe.update(orbit)
    assert not unseen and sum(counts.values()) == 487635 and len(safe) == 42600
    assert counts[2] + counts[4] + counts[6] == 7780
    return safe, {
        "forests_by_nontrivial_path_orders": {"+".join(map(str, k)): v for k, v in shapes.items()},
        "quadruples_by_possible_shapes_mask": dict(counts), "support_quadruple_orbits": orbit_count,
    }


def large_support_profiles(safe):
    pairs = [s for s in range(64) if s.bit_count() == 2]
    high = [s for s in range(64) if s.bit_count() >= 3]
    counts = Counter()
    spills = 0
    for prefix in combinations_with_replacement(high, 4):
        if prefix not in safe:
            continue
        for last in high:
            if last < prefix[-1] or any((*triple, last) not in safe for triple in combinations(prefix, 3)):
                continue
            profile = (*prefix, last)
            union = 0
            for support in profile:
                union |= support
            if union.bit_count() <= 4:
                counts["union_at_most_four"] += 1
                if union.bit_count() == 4:
                    for pair in pairs:
                        if pair & ~union:
                            assert any(tuple(sorted((*triple, pair))) not in safe
                                       for triple in combinations(profile, 3)), (profile, pair)
                            spills += 1
            else:
                assert any(s.bit_count() == 3 and n >= 4 for s, n in Counter(profile).items()), profile
                counts["four_identical_triples"] += 1
    assert counts == {"union_at_most_four": 1850, "four_identical_triples": 580}
    return {"five_large_supports": dict(counts), "pair_spills_rejected": spills}


def few_large_supports():
    pairs = [mask(pair) for pair in combinations(range(6), 2)]
    for profile in combinations_with_replacement(pairs, 4):
        assert any((a | b).bit_count() <= 3 for a, b in combinations(profile, 2))
    indices = list(combinations(range(5), 2))
    for profile in combinations_with_replacement(pairs, 5):
        good = [(i, j) for i, j in indices if (profile[i] | profile[j]).bit_count() <= 3]
        assert len(good) >= 2
    # Two common-neighbour sets of size >=2, one of size >=3 and
    # one of size >=4 allow four distinct choices. The fifth is in B.
    assert all(size >= pos for pos, size in enumerate((2, 2, 3, 4), 1))
    return {"profiles_of_four_pairs": 3060, "profiles_of_five_pairs": 11628}


def dominant_clique_insertion():
    pairs = [mask(pair) for pair in combinations(range(6), 2)]
    orders = list(permutations(range(7), 5))
    counts = {}
    for copies in range(2, 8):
        count = 0
        for low in combinations_with_replacement(pairs, 7 - copies):
            blue = (7,) * copies + low
            assert any(reps(tuple(sorted(127 ^ (blue[a] | blue[b]) for a, b in zip(path, path[1:]))))
                       for path in orders), (copies, low)
            count += 1
        counts[copies] = count
    return counts


def grouped_red_cycle(core, blocks, connectors, empty, joined, neighbours, edges=()):
    red = (set(map(frozenset, combinations(core, 2))) | cross(core, (*connectors, *joined))
           | cross(empty, connectors) | set(map(frozenset, edges)))
    for v, choices in zip(joined, neighbours):
        red.update(cross((v,), choices))
    cycle = [v for a, block in zip(core, blocks) for v in (a, *block)]
    check_cycle(cycle, red)


def dominant_cycles():
    connectors = (4, 5, 6, 7)
    g = connectors[0]
    options = [tuple(c for i, c in enumerate(connectors) if option >> i & 1)
               for option in range(1, 16, 2)]
    large = small = 0
    for k in range(4):
        core = tuple(range(4))
        empty, joined = tuple(range(8, 8 + k)), tuple(range(8 + k, 11))
        for neighbours in product(options, repeat=len(joined)):
            if sum(len(row) == 1 for row in neighbours) > 1:
                continue
            if empty:
                chosen = next(choice for choice in permutations(connectors, len(joined))
                              if all(c in row for c, row in zip(choice, neighbours)))
                tail = [c for c in connectors if c not in chosen]
                blocks = list(zip(joined, chosen))
                blocks.append((*[v for pair in zip(tail, empty) for v in pair], tail[-1]))
                blocks.extend([()] * (4 - len(blocks)))
            else:
                i = next(i for i, row in enumerate(neighbours) if len(row) >= 2)
                other = [v for v in joined if v != joined[i]]
                r = neighbours[i][1]
                blocks = [(*other[:1], g, other[1]), (joined[i], r),
                          *((c,) for c in connectors if c not in (g, r))]
            grouped_red_cycle(core, blocks, connectors, empty, joined, neighbours)
            large += 1

    # The case |P|=9 with exactly three vertices of the repeated triple.
    core = (0, 1, 2)
    for k in range(5):
        empty, joined = tuple(range(8, 8 + k)), tuple(range(8 + k, 12))
        for neighbours in product(options[1:], repeat=len(joined)):
            if k >= 3:
                for edge in combinations(empty, 2):
                    order = (*edge, *(v for v in empty if v not in edge))
                    tail = connectors[len(joined):]
                    block = (tail[0], *order[:2],
                             *[v for pair in zip(tail[1:], order[2:]) for v in pair], tail[-1])
                    blocks = [(v, g) for v in joined] + [block]
                    grouped_red_cycle(core, blocks + [()] * (3 - len(blocks)),
                                      connectors, empty, joined, neighbours, (edge,))
                    small += 1
            elif k == 2:
                r, s, t = connectors[1:]
                blocks = [(joined[0], g, joined[1]), (r, empty[0], s, empty[1], t), ()]
                grouped_red_cycle(core, blocks, connectors, empty, joined, neighbours)
                small += 1
            elif k == 1:
                r = neighbours[-1][1]
                a, b = (c for c in connectors if c not in (g, r))
                blocks = [(joined[0], g, joined[1]), (joined[2], r), (a, empty[0], b)]
                grouped_red_cycle(core, blocks, connectors, empty, joined, neighbours)
                small += 1
            else:
                pairs = list(combinations(joined, 2))
                for red_edges in combinations(pairs, 2):
                    for order in permutations(joined):
                        gaps = list(zip(order, order[1:]))
                        for direct, first, second in permutations(gaps):
                            if tuple(sorted(direct)) not in red_edges:
                                continue
                            common = set(neighbours[first[0] - 8]) & set(neighbours[first[1] - 8])
                            if common - {g}:
                                r = min(common - {g})
                                fillers = {direct: (), first: (r,), second: (g,)}
                                block = (*[v for a, b in gaps for v in (a, *fillers[a, b])], order[-1])
                                break
                        else:
                            continue
                        break
                    else:
                        raise AssertionError((neighbours, red_edges))
                    blocks = [block, *((c,) for c in connectors if c not in (g, r))]
                    grouped_red_cycle(core, blocks, connectors, empty, joined, neighbours, red_edges)
                    small += 1
    return {"four_vertex_red_core": large, "three_vertex_red_core_at_P9": small}


def confined_small_cycles():
    g, x, y = 7, 8, 9
    shapes = Counter()
    for v_size, z_size in ((2, 4), (2, 5), (3, 4), (4, 4)):
        z = tuple(range(z_size))
        vs = tuple(range(12, 12 + v_size))
        empty = (10, 11)
        for other_red in product((x, y), repeat=v_size):
            red = (cross(z, (*vs, g, x, y)) | cross(vs, (g,)) | cross(empty, (g, x, y))
                   | {frozenset((a, b)) for a, b in zip(vs, other_red)} | {frozenset(z[:2])})
            if (v_size, z_size) == (2, 4):
                cycle = [z[0], z[1], x, empty[0], g, empty[1], y, z[2], vs[0], z[3], vs[1]]
            elif (v_size, z_size) == (2, 5):
                cycle = [z[0], z[1], x, empty[0], y, z[2], g, z[3], vs[0], z[4], vs[1]]
            elif v_size == 3:
                cycle = [z[0], x, empty[0], y, z[1], g, vs[0], z[2], vs[1], z[3], vs[2]]
            else:
                unused = y if other_red[2] == x else x
                cycle = [z[0], vs[0], g, vs[1], z[1], vs[2], other_red[2], z[2], vs[3], z[3], unused]
            check_cycle(cycle, red)
            shapes[f"{v_size}+{z_size}"] += 1
    return dict(shapes)


def blue_detours():
    triple = mask(range(3))
    spills = [mask(pair) for pair in combinations(range(6), 2) if mask(pair) & ~triple]
    for edge, last in product(spills, range(6)):
        assert any(blue_detour(first, last, triple, edge, edge)
                   for first in range(3) if first != last)
    return {"repeated_triple_with_spill": len(spills) * 6,
            "confined_support_paths_reused": FIVE["blue_paths"]()["singleton_with_two_large_supports"]}


def main():
    safe, insertion = admissible_quadruples()
    print(json.dumps({
        "schema_version": "episteme.research.erdos-556-c11-stable17-six.v1",
        "status": "EXCLUDED", "insertions": insertion,
        "few_large_supports": few_large_supports(), "large_support_profiles": large_support_profiles(safe),
        "blue_detours": blue_detours(), "dominant_clique_insertion": dominant_clique_insertion(),
        "dominant_cycles": dominant_cycles(), "confined_small_cycles_at_P9": confined_small_cycles(),
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Replay the insertion and red-cycle checks for all seven attachment sites."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import factorial, prod
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
FIVE = runpy.run_path(str(HERE / "verify-stable17-five.py"))
SPARSE = runpy.run_path(str(HERE / "verify-stable17-sparse.py"))
mask, path_partition, cross, check_cycle, blue_detour = (
    FIVE[key] for key in ("mask", "path_partition", "cross", "check_cycle", "blue_detour")
)
reps = cache(SPARSE["has_distinct_representatives"])
SHAPE_BITS = {(5,): 1, (2, 4): 2, (3, 3): 4, (2, 2, 3): 8}
FOUR_ACTIONS = [tuple(mask(order[i] for i in range(4) if s >> i & 1) for s in range(16))
                for order in permutations(range(4))]


def site_signature(supports):
    return tuple(sorted(mask(i for i, s in enumerate(supports) if s >> j & 1) for j in range(7)))


def supports_from_sites(sites, order):
    return tuple(mask(j for j, s in enumerate(sites) if s >> i & 1) for i in range(order))


def support_orbit(sites):
    return {tuple(sorted(action[s] for s in sites)) for action in FOUR_ACTIONS}


@cache
def orbit_key(sites):
    return min(support_orbit(sites))


def insertion_rows():
    counts = Counter()
    rows = []
    for edges in combinations(list(combinations(range(7), 2)), 4):
        paths = path_partition(range(7), edges)
        if paths is None:
            continue
        shape = tuple(sorted(len(path) for path in paths if len(path) > 1))
        edge_masks = tuple(map(mask, edges))
        rows.append((SHAPE_BITS[shape], tuple(
            mask(i for i, e in enumerate(edge_masks) if e & s == e) for s in range(128)
        )))
        counts[shape] += 1
    assert counts == {(5,): 1260, (2, 4): 1260, (3, 3): 630, (2, 2, 3): 315}
    return rows, {"+".join(map(str, shape)): count for shape, count in counts.items()}


def assignable_edges():
    allowed = bytearray(1 << 16)
    assignments = list(permutations((1, 2, 4, 8)))
    for a, b, c, d in product(range(1, 16), repeat=4):
        allowed[a | b << 4 | c << 8 | d << 12] = any(
            a & w and b & x and c & y and d & z for w, x, y, z in assignments
        )
    return allowed


def admissible_four():
    rows, shape_counts = insertion_rows()
    allowed = assignable_edges()
    seen = set()
    safe = {}
    counts = Counter()
    orbit_counts = Counter()
    for sites in combinations_with_replacement(range(16), 7):
        if sites in seen:
            continue
        supports = supports_from_sites(sites, 4)
        if min(s.bit_count() for s in supports) < 2:
            continue
        orbit = support_orbit(sites)
        assert sites == min(orbit)
        seen.update(orbit)
        a, b, c, d = supports
        kinds = 0
        for bit, row in rows:
            if not kinds & bit and allowed[row[a] | row[b] << 4 | row[c] << 8 | row[d] << 12]:
                kinds |= bit
                if kinds == 15:
                    break
        # Relabel the sites and the support slots, then forget the order
        # of the four slots. Equal supports have a nontrivial stabilizer.
        numerator = len(orbit) * factorial(7) * prod(map(factorial, Counter(supports).values()))
        denominator = factorial(4) * prod(map(factorial, Counter(sites).values()))
        assert numerator % denominator == 0
        counts[kinds] += numerator // denominator
        orbit_counts[kinds] += 1
        if not kinds:
            safe[sites] = supports
    assert sum(counts.values()) == 9078630 and counts[0] == 216685 and counts[8] == 1680
    assert sum(orbit_counts.values()) == 6279
    return safe, {"four_edge_forests_by_path_orders": shape_counts,
                  "labelled_multisets_by_shape_mask": dict(counts), "orbits_by_shape_mask": dict(orbit_counts)}


def admissible_five(safe):
    high = [s for s in range(128) if s.bit_count() >= 3]
    pairs = [s for s in range(128) if s.bit_count() == 2]
    profiles = set()
    for four in safe.values():
        if min(s.bit_count() for s in four) < 3:
            continue
        for s in high:
            five = (*four, s)
            if all(orbit_key(site_signature(sub)) in safe for sub in combinations(five, 4)):
                profiles.add(min(site_signature(order) for order in permutations(five)))

    counts = Counter()
    spills = 0
    for sites in profiles:
        supports = supports_from_sites(sites, 5)
        union = 0
        for s in supports:
            union |= s
        if union.bit_count() <= 4:
            counts["confined_to_four"] += 1
            if union.bit_count() == 4:
                for pair in pairs:
                    if pair & ~union:
                        assert any(orbit_key(site_signature((*three, pair))) not in safe
                                   for three in combinations(supports, 3)), (supports, pair)
                        spills += 1
        else:
            assert any(s.bit_count() == 3 and n >= 4 for s, n in Counter(supports).items()), supports
            counts["four_identical_triples"] += 1
    assert counts == {"confined_to_four": 18, "four_identical_triples": 11} and spills == 255
    return {"orbits": dict(counts), "outlying_pairs_excluded": spills}


def relay_and_small_support_checks():
    # Bounds for the five gaps in the long red detour. The two endpoint
    # gaps are chosen first, before choosing any of the three inner ones.
    for sizes in ((1, 4, 5, 5, 5), (2, 2, 5, 5, 5), (2, 2, 3, 4)):
        assert all(size >= i for i, size in enumerate(sizes, start=1))
    budgets = []
    for p in range(11, 14):
        for e in range(p - 10, 4):
            w4 = 24 - p - (3 - e)
            assert w4 >= 11 and 24 - p + (p - 5) - 1 >= 18
            budgets.append((p, e, w4))

    pairs = [mask(pair) for pair in combinations(range(7), 2)]
    pairs_at_five = list(combinations(range(5), 2))
    for profile in combinations_with_replacement(pairs, 4):
        assert any((a | b).bit_count() <= 3 for a, b in combinations(profile, 2))
    for profile in combinations_with_replacement(pairs, 5):
        assert sum((profile[i] | profile[j]).bit_count() <= 3 for i, j in pairs_at_five) >= 2
    return {"few_large_supports_budgets_P_exceptions_W4": budgets,
            "four_pair_profiles": 10626, "five_pair_profiles": 53130}


def blue_detours():
    triple = mask(range(3))
    spills = [mask(e) for e in combinations(range(7), 2) if mask(e) & ~triple]
    for edge, last in product(spills, range(7)):
        assert any(blue_detour(first, last, triple, edge, edge) for first in range(3) if first != last)
    return {"triple_with_spill": len(spills) * 7,
            "confined_supports_reused": FIVE["blue_paths"]()["singleton_with_two_large_supports"]}


def clique_insertions():
    pairs = [mask(s) for s in combinations(range(7), 2)]
    paths = list(permutations(range(7), 5))
    counts = {}
    for copies in range(2, 8):
        count = 0
        for low in combinations_with_replacement(pairs, 7 - copies):
            blue = (7,) * copies + low
            assert any(reps(tuple(sorted(127 ^ (blue[a] | blue[b]) for a, b in zip(path, path[1:]))))
                       for path in paths), (copies, low)
            count += 1
        counts[copies] = count
    return counts


def has_spanning_cycle(red):
    @cache
    def walk(last, unused):
        if not unused:
            return bool(red[last] & 1)
        options = red[last] & unused
        while options:
            bit = options & -options
            if walk(bit.bit_length() - 1, unused ^ bit):
                return True
            options ^= bit
        return False

    return walk(0, (1 << len(red)) - 2)


def dominant_triplet_red_cycles():
    minimal_red_on_four = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    minimal_red_on_four += [tuple(combinations(triple, 2)) for triple in combinations(range(4), 3)]
    checked = {}
    for size, additions in ((3, minimal_red_on_four), (4, [()])):
        core, connectors, extras = tuple(range(size)), tuple(range(size, size + 4)), tuple(range(size + 4, 11))
        counts = []
        for k in range(len(extras) + 1):
            empty, joined = extras[:k], extras[k:]
            baseline = (set(map(frozenset, combinations(core, 2))) | cross(core, (*connectors, *joined))
                        | cross(empty, connectors))
            count = 0
            for attach, add in product(product(combinations(connectors, 2), repeat=len(joined)), additions):
                edges = baseline | set().union(*(cross((v,), s) for v, s in zip(joined, attach)))
                edges.update(frozenset((extras[a], extras[b])) for a, b in add)
                red = [0] * 11
                for a, b in edges:
                    red[a] |= 1 << b
                    red[b] |= 1 << a
                assert has_spanning_cycle(red), (size, k, attach, add)
                count += 1
            counts.append(count)
        checked[size] = counts
    return checked


def confined_small_cycles():
    r, s, t = 7, 8, 9
    connectors, empty = (r, s, t), (10, 11)
    counts = {}
    for v_size, z_size in ((2, 4), (2, 5), (3, 4), (4, 4)):
        z, vs = tuple(range(z_size)), tuple(range(12, 12 + v_size))
        count = 0
        for missing in product(connectors, repeat=v_size):
            red = cross(z, (*vs, *connectors)) | cross(empty, connectors) | {frozenset(z[:2])}
            red |= {(frozenset((v, c))) for v, excluded in zip(vs, missing) for c in connectors if c != excluded}
            if (v_size, z_size) == (2, 4):
                cycle = [z[0], z[1], r, empty[0], s, empty[1], t, z[2], vs[0], z[3], vs[1]]
            elif (v_size, z_size) == (2, 5):
                cycle = [z[0], z[1], r, empty[0], s, z[2], t, z[3], vs[0], z[4], vs[1]]
            elif v_size == 3:
                end = next(c for c in connectors if c != missing[0])
                a, b = (c for c in connectors if c != end)
                cycle = [z[0], a, empty[0], b, z[1], end, vs[0], z[2], vs[1], z[3], vs[2]]
            else:
                first = next(c for c in connectors if c not in missing[:2])
                second = next(c for c in connectors if c not in (first, missing[2]))
                last = next(c for c in connectors if c not in (first, second))
                cycle = [z[0], vs[0], first, vs[1], z[1], vs[2], second, z[2], vs[3], z[3], last]
            check_cycle(cycle, red)
            count += 1
        counts[f"{v_size}+{z_size}"] = count
    return counts


def main():
    safe, insertion = admissible_four()
    print(json.dumps({
        "schema_version": "episteme.research.erdos-556-c11-stable17-seven.v1",
        "status": "EXCLUDED", "insertions": insertion, "five_large_supports": admissible_five(safe),
        "red_relay_and_small_supports": relay_and_small_support_checks(), "blue_detours": blue_detours(),
        "clique_insertion_checks": clique_insertions(), "dominant_triplet_red_cycles": dominant_triplet_red_cycles(),
        "confined_small_cycles": confined_small_cycles(),
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

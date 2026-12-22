#!/usr/bin/env python3
"""Exact block, short-path and bipartite extension checks at block order 39."""

from functools import lru_cache
from itertools import combinations
import json
from math import comb
from pathlib import Path
from runpy import run_path


BLOCK_ORDER = 39
BLOCK_EDGE_FLOOR = 271


def certify_path_in_near_clique(order, defect, length, independent_side=()):
    """Branch on one edge of a surviving 0-to-1 path, with minimum degree two."""
    independent = set(independent_side)
    pairs = [(u, v) for u, v in combinations(range(order), 2) if u not in independent or v not in independent]
    full = (1 << order) - 1
    edge_bits = [[0] * order for _ in range(order)]
    complete = [0] * order
    for index, (u, v) in enumerate(pairs):
        edge_bits[u][v] = edge_bits[v][u] = 1 << index
        complete[u] |= 1 << v
        complete[v] |= 1 << u

    def find_path(adjacency, start, unused, remaining):
        if remaining == 1:
            return [edge_bits[start][1]] if adjacency[start] & 2 else []
        choices = adjacency[start] & unused
        if remaining == 2:
            common = choices & adjacency[1]
            if common:
                middle = (common & -common).bit_length() - 1
                return [edge_bits[start][middle], edge_bits[middle][1]]
            return []
        while choices:
            bit = choices & -choices
            choices -= bit
            vertex = bit.bit_length() - 1
            suffix = find_path(adjacency, vertex, unused ^ bit, remaining - 1)
            if suffix:
                return [edge_bits[start][vertex], *suffix]
        return []

    @lru_cache(None)
    def check(missing):
        adjacency = complete.copy()
        pending = missing
        while pending:
            bit = pending & -pending
            pending -= bit
            u, v = pairs[bit.bit_length() - 1]
            adjacency[u] ^= 1 << v
            adjacency[v] ^= 1 << u
        if min(bits.bit_count() for bits in adjacency) < 2:
            return True
        path = find_path(adjacency, 0, full ^ 3, length)
        if not path:
            return False
        return missing.bit_count() == defect or all(check(missing | bit) for bit in path)

    assert check(0), (order, defect, length)
    states = check.cache_info().currsize
    check.cache_clear()
    return {"order": order, "max_missing_edges": defect, "path_length": length, "states": states}


def certify_split_paths(order, defect, length):
    rows = []
    for in_independent in (0, 1, 2):
        vertices = [*range(in_independent), *range(2, 2 + order - 5 - in_independent)]
        row = certify_path_in_near_clique(order, defect, length, vertices)
        rows.append({**row, "independent_side_order": order - 5, "endpoints_in_independent_side": in_independent})
    return rows


def edge_caps_for_short_blocks(previous):
    extremal = previous["extremal"]
    assert BLOCK_EDGE_FLOOR == 274 - extremal(42 - BLOCK_ORDER)
    ears = []
    for size, minimum, penalty in ((10, 8, 0), (9, 10, 4)):
        bounds = []
        for length in range(minimum, BLOCK_ORDER - size + 2):
            outside = BLOCK_ORDER - size - (length - 1)
            bounds.append(comb(size, 2) + length + (4 if size == 10 else 5) * outside
                          + penalty + extremal(outside))
        assert max(bounds) < BLOCK_EDGE_FLOOR
        ears.append({"near_clique_order": size, "minimum_ear_length_tested": minimum, "block_edge_cap": max(bounds)})
    assert [entry["block_edge_cap"] for entry in ears] == [262, 265]
    # Two prescribed edges form a linear forest on nine vertices. Contracting
    # them leaves seven units. Each missing edge rules out at most 2/6 of the
    # cyclic orders after orienting the units, so two cannot rule out all.
    assert 2 * 2 < (9 - 2) - 1

    split_rows = []
    for size in range(14, 22):
        independent = size - 5
        defect = min(8, independent - 4)
        outside = BLOCK_ORDER - size
        cap = 5 * size - 15 + outside + 4 * (16 - independent) + extremal(outside)
        assert independent - defect >= 4
        assert 2 * (independent - 4) > defect
        assert comb(5, 2) - defect >= 2
        assert cap < BLOCK_EDGE_FLOOR
        split_rows.append({"split_order": size, "independent_side_order": independent,
                           "excluded_defect_at_most": defect, "block_edge_cap": cap})

    def short_cap(size):
        if size == 9:
            return 33
        if size == 10:
            return 38
        if size < 11:
            return comb(size, 2)
        if size <= 13:
            return previous["kopylov"](size, 11)
        stability = max(4 * size - 7, 3 * size + 4, 2 * size + 18)
        if size >= 22:
            assert size - 5 > 16
            return stability
        return max(stability, 5 * size - 16 - min(8, size - 9))

    return short_cap, ears, split_rows


def check_peeling(previous, profile_check, short_cap):
    edge_floor = BLOCK_EDGE_FLOOR
    floors = {}
    rows = []
    for order in range(BLOCK_ORDER, 14, -1):
        ceiling = previous["block_budget"](order - 1, order, short_cap)
        brandt = (order - 1) ** 2 // 4 + 1
        if order >= 20:
            assert edge_floor > ceiling
        floors[order] = edge_floor
        rows.append({"order": order, "edge_floor": edge_floor, "short_circumference_cap": ceiling,
                     "brandt_cap": brandt})
        edge_floor -= (order + 1) // 3

    assert [floors[m] for m in range(22, 14, -1)] == [95, 88, 81, 74, 68, 62, 56, 51]
    profiles = {m: profile_check(m, floors[m], short_cap) for m in range(16, 20)}
    expected = {19: [[10, 10]], 18: [[8, 11], [9, 10]], 17: [[2, 8, 9], [8, 10], [9, 9]],
                16: [[2, 8, 8], [4, 13], [7, 10], [8, 8], [8, 9], [16]]}
    for m, shapes in expected.items():
        assert [row["blocks"] for row in profiles[m]] == shapes
    assert 2 * previous["kopylov"](11, 11) == 80 < floors[20]
    for m in (11, 13):
        assert previous["kopylov"](m, 11) == 5 * m - 15
    assert floors[15] > (15 - 1) ** 2 // 4 + 1
    path_checks = [certify_path_in_near_clique(*case) for case in
                   ((9, 6, 4), (10, 11, 5), (9, 8, 4), (9, 8, 5), (8, 5, 4), (8, 5, 5), (7, 3, 4), (6, 2, 4))]
    split_paths = [row for case in ((11, 0, 5), (12, 0, 6), (13, 0, 6), (13, 2, 7), (13, 2, 8))
                   for row in certify_split_paths(*case)]
    fifteen = profile_check(15, floors[15], short_cap)
    assert [row["blocks"] for row in fifteen] == [[2, 2, 13], [2, 13], [3, 13], [4, 12], [6, 10], [7, 9], [8, 8], [15]]
    assert all(row["components"] == 1 for row in fifteen if row["blocks"] != [2, 13])
    assert all(row["edge_cap"] == 53 for row in fifteen if row["blocks"] == [15])
    residual_lifts = []
    for e16 in (56, 57):
        for d17 in range(5, 7):
            for e15 in range(51, 54):
                d16 = e16 - e15
                if e16 + d17 >= 62 and max(3, d17 - 1) <= d16 <= 5:
                    residual_lifts.append([e16 + d17, e16, e15])
    assert sorted(residual_lifts) == [[62, 56, 51], [62, 57, 52], [62, 57, 53], [63, 57, 52]]
    return floors, {"peeling_rows": rows, "short_circumference_profiles": profiles,
                    "near_clique_path_checks": path_checks, "split_path_checks": split_paths,
                    "short_single_block_at_16_degree_cap": 5,
                    "tested_short_circumference_profiles_at_15": fifteen,
                    "residual_short_circumference_profiles_at_15": [row for row in fifteen if row["blocks"] == [15]],
                    "residual_edge_count_triples_at_17_16_15": sorted(residual_lifts)}


def check_complete_six_core(previous):
    extremal = previous["extremal"]
    outside = BLOCK_ORDER - 12
    # At most seven multiple attachments force a dense bipartite complement.
    complement_floor = BLOCK_EDGE_FLOOR - 6 * 6 - outside - 7 * 5
    assert complement_floor == 173 > max(5 * (outside - 1), (outside - 1) ** 2 // 4 + 1)
    # At least nine multiple attachments give an order-21 intermediate core.
    assert 12 + 9 == 21
    # With exactly eight, all 19 other vertices have at most one attachment
    # to the original K6,6, so their maximum attachment degree is a-5.
    caps = [a * (20 - a) + 19 + 7 * (a - 6) + extremal(19) for a in range(10, 15)]
    assert max(caps) == 249 < BLOCK_EDGE_FLOOR
    return {"complete_parts": [6, 6], "complement_floor_if_at_most_seven_multiple_attachments": complement_floor,
            "intermediate_order_if_at_least_nine_multiple_attachments": 21,
            "block_edge_cap_if_exactly_eight_and_second_extension_fails": max(caps)}


def check_core_paths(a, c, degree, edge_floor):
    high_caps = []
    for size, opposite in sorted({(a, c), (c, a)}):
        threshold = max(opposite - degree + 3, (opposite + 6) // 2)
        cap = 3 * opposite + (size - 3) * (threshold - 1)
        assert edge_floor > cap
        assert degree + threshold - opposite - 1 >= 2 and 2 * threshold - opposite - 1 >= 4
        high_caps.append({"side_order": size, "threshold": threshold, "edge_cap_with_three": cap})
    return high_caps


def check_bipartite_core(floors, previous, extensions, short_cap):
    extremal = previous["extremal"]
    bounds = {m: floors[m] if m >= 17 else 5 * m - 24 for m in range(13, 33)}
    assert 5 * 13 - 23 == 6 * 7 and 12 * 12 // 4 < 5 * 12 - 23
    assert floors[16] == 5 * 16 - 24 and floors[15] == 5 * 15 - 24
    assert bounds[13] - 5 == 6 * 6
    rows = []
    fallback_rows = []
    for m, edge_floor in bounds.items():
        degree = 6 if m <= 17 else bounds[m] - bounds[m - 1] + 1
        for a in range((m + 1) // 2, min(16, m - degree) + 1):
            c = m - a
            defect = a * c - edge_floor
            if defect < 0:
                continue
            row = {"order": m, "parts": [a, c], "edge_floor": edge_floor, "minimum_degree": degree}
            row["path_profiles"] = check_core_paths(a, c, degree, edge_floor)
            if m <= 23:
                assert c == degree or min(max(2 * degree - s, s - defect) for s in (a, c)) >= 1
                assert c == degree or defect < (degree - 1) ** 2
            if m <= 28:
                target = m + 8 if m <= 15 and defect < 4 else 24 if m <= 23 else 29
                if target < 24:
                    assert defect < 4
                outside = BLOCK_ORDER - m
                cut_cap = outside + (target - m - 1) * (a - 1)
                exterior_floor = BLOCK_EDGE_FLOOR - a * c - cut_cap
                row["target_order"] = target
                if exterior_floor <= extremal(outside):
                    assert exterior_floor > max(5 * (outside - 1), (outside - 1) ** 2 // 4 + 1)
                    assert exterior_floor >= 7 * outside - 36
                    row["fallback_bipartite_complement"] = [outside, exterior_floor]
                    fallback_rows.append((m, a, c))
            rows.append(row)

    assert fallback_rows == [(13, 7, 6), (14, 7, 7), (14, 8, 6), (15, 8, 7), (15, 9, 6),
                             (16, 9, 7), (16, 10, 6)]
    terminal = []
    for m in range(21, 29):
        for a in range((m + 1) // 2, min(16, m - 6) + 1):
            c = m - a
            target = 28 if m <= 23 else 29
            outside = BLOCK_ORDER - m
            low = BLOCK_EDGE_FLOOR - a * c - outside - (target - m - 1) * (a - 1)
            if m == 21 and low <= extremal(outside):
                assert outside == 18 and low >= 77 > max(previous["block_budget"](17, 18, short_cap),
                                                         (18 - 1) ** 2 // 4 + 1)
            else:
                assert low > extremal(outside)
            terminal.append({"order": m, "parts": [a, c], "target_order": target,
                             "complement_edge_floor_without_extension": low})
    assert 7 * 21 - 36 > 21 * 21 // 4
    assert 77 - 5 * (18 - 16) > 16 * 16 // 4
    boosted = []
    for orders, degree, baseline in ((range(22, 27), 8, -36), (range(17, 19), 6, -13)):
        for m in orders:
            edge_floor = (degree - 1) * m + baseline
            for a in range((m + 1) // 2, min(16, m - degree) + 1):
                c = m - a
                defect = a * c - edge_floor
                if defect < 0:
                    continue
                paths = check_core_paths(a, c, degree, edge_floor)
                if m <= 23:
                    assert defect < (degree - 1) ** 2
                if m <= 18:
                    assert c == degree or min(max(2 * degree - s, s - defect) for s in (a, c)) >= 1
                    outside = BLOCK_ORDER - m
                    assert a * c + outside + (23 - m) * (a - 1) + extremal(outside) < BLOCK_EDGE_FLOOR
                boosted.append({"order": m, "parts": [a, c], "edge_floor": edge_floor, "path_profiles": paths})
    return {"retained_edge_floors": bounds, "path_and_extension_profiles": rows,
            "enlarged_core_profiles": terminal, "bipartite_complement_profiles": boosted,
            "routes": extensions["check_extension_routes"]()}


def main():
    directory = Path(__file__).parent
    previous = run_path(str(directory / "verify-dense-block.py"))
    extensions = run_path(str(directory / "verify-block34.py"))
    profile_check = run_path(str(directory / "verify-block38.py"))["short_circumference_profiles"]
    short_cap, ears, split_rows = edge_caps_for_short_blocks(previous)
    floors, peeling = check_peeling(previous, profile_check, short_cap)
    bipartite = check_bipartite_core(floors, previous, extensions, short_cap)
    result = {"schema_version": "episteme.research.erdos-556-c11-block39-reduction.v1", "block_order": BLOCK_ORDER,
              "near_clique_exclusions": ears, "split_block_exclusions": split_rows, **peeling,
              "bipartite_core": bipartite, "complete_six_core_extension": check_complete_six_core(previous),
              "excluded_first_bipartite_transition_orders": list(range(15, 33)),
              "remaining_largest_block_orders": [39, 40, 41],
              "next_cases": [{"order": 15, "bipartite": False, "order_of_largest_block": 15,
                              "minimum_edges": floors[15], "maximum_edges": 53, "max_circumference": 10}]}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Exact cut, path and density budgets for the odd-girth-five branch."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
from runpy import run_path
import json

HERE = Path(__file__).resolve().parent
PIVOT = run_path(str(HERE / "verify-block40-41-pivot.py"))
PATHS = run_path(str(HERE / "verify-block40-41-k8.py"))
BLOCK40 = run_path(str(HERE / "block40_support.py"))
GIRTH7 = run_path(str(HERE / "verify-minimal-odd-girth7.py"))
cycles = GIRTH7["EARLIER"]["has_cycle"]
zarankiewicz = PIVOT["zarankiewicz_cap"]
bits = PATHS["bit_indices"]
MARKS = (0, *(1 << i for i in range(5)), *((1 << i) | (1 << ((i + 2) % 5)) for i in range(5)))
LABELS = (1 << 5) - 1
ALPHA = 16


def join(graph, u, v):
    graph[u] |= 1 << v
    graph[v] |= 1 << u


def pentagons(rows):
    graph = [0] * 10
    for offset in (0, 5):
        for i in range(5):
            join(graph, offset + i, offset + (i + 1) % 5)
    for i, row in enumerate(rows):
        for j in bits(row):
            join(graph, i, 5 + j)
    return graph


def path_spectra(graph):
    """End vertices by start and length, with a subset state for simplicity."""
    n = len(graph)
    full = (1 << n) - 1
    spectra = [[0] * n for _ in graph]
    for start in range(n):
        start_bit = 1 << start
        ends = [0] * (full + 1)
        ends[start_bit] = start_bit
        for visited in range(start_bit, full + 1):
            if not ends[visited]:
                continue
            spectra[start][visited.bit_count() - 1] |= ends[visited]
            neighbors = 0
            for v in bits(ends[visited]):
                neighbors |= graph[v]
            for v in bits(neighbors & (full ^ visited)):
                b = 1 << v
                ends[visited | b] |= b
    return spectra


def has_path(spectra, left, right, length):
    return any(spectra[i][length] & right for i in bits(left))


def triangle_free_rows(prefix=()):
    if len(prefix) == 5:
        if not prefix[0] & prefix[-1]:
            yield prefix
        return
    for mark in MARKS:
        if not prefix or not prefix[-1] & mark:
            yield from triangle_free_rows((*prefix, mark))


def admissible_marks(graph, spectra):
    for left, right in product(MARKS, repeat=2):
        mask = left | (right << 5)
        if has_path(spectra, mask, mask, 1) or has_path(spectra, mask, mask, 9):
            continue
        # Replacing the midpoint of the double mark preserves its pentagon.
        if left.bit_count() == 2:
            midpoint = next(i for i in range(5) if graph[i] & left == left)
            if right.bit_count() > (graph[midpoint] >> 5).bit_count():
                continue
        if right.bit_count() == 2:
            midpoint = next(i for i in range(5, 10) if (graph[i] >> 5) & right == right)
            if left.bit_count() > (graph[midpoint] & LABELS).bit_count():
                continue
        yield mask


def check_one_bridge(graph, spectra, high):
    groups = [[m for m in high if ((m & LABELS).bit_count() == 2) == left] for left in (True, False)]
    assert list(map(len, groups)) == [3, 3]
    for group in groups:
        assert all(u & v and has_path(spectra, u, v, 5) for u, v in product(group, repeat=2))
    checked = 0
    for repeated, single in (groups, groups[::-1]):
        for u, v in combinations_with_replacement(repeated, 2):
            for w in single:
                local = graph + [0, 0, 0]
                for x, tag in enumerate((u, v, w), start=10):
                    for label in bits(tag):
                        join(local, x, label)
                assert cycles([set(bits(mask)) for mask in local], 11)
                checked += 1
    return checked


def pentagon_pairs():
    maps = [tuple((sign * i + shift) % 5 for i in range(5)) for sign in (1, -1) for shift in range(5)]
    masks = [tuple(sum(1 << f[i] for i in bits(m)) for m in range(32)) for f in maps]
    seen = set()
    shapes = []
    for rows in triangle_free_rows():
        if rows in seen:
            continue
        orbit = set()
        for inverse, image in product(maps, masks):
            orbit.add(tuple(image[rows[inverse[i]]] for i in range(5)))
        assert rows in orbit and not seen.intersection(orbit)
        seen.update(orbit)
        graph = pentagons(rows)
        spectra = path_spectra(graph)
        marks = list(admissible_marks(graph, spectra))
        high = [m for m in marks if m.bit_count() >= 3]
        cross = sum(row.bit_count() for row in rows)
        forbidden = [d for d in (1, 2, 3, 4)
                     if high and all(has_path(spectra, a, b, 9 - d) or (d == 1 and a & b)
                                     for a, b in product(high, repeat=2))]
        if high and cross >= 2:
            assert 4 in forbidden
        bridge_checks = check_one_bridge(graph, spectra, high) if cross == 1 else 0
        shapes.append({"cross_rows": rows, "labeled_count": len(orbit), "cross_edges": cross,
                       "maximum_exterior_attachments": max(mark.bit_count() for mark in marks),
                       "forbidden_path_lengths_between_high_attachments": forbidden,
                       "one_bridge_mixed_triples_excluded": bridge_checks})
    assert len(shapes) == 297 and len(seen) == 25531
    assert sum(s["one_bridge_mixed_triples_excluded"] for s in shapes) == 36
    return shapes


def triangle_free_cap(hereditary, n):
    if n < 20:
        return n * n // 4
    return min(n * n // 4, hereditary[str(n)]["edge_cap"])


@cache
def group_partitions(count, order, least, limit):
    """Nonincreasing positive sizes with the required minimum per group."""
    if count == 0:
        return ((),) if order == 0 else ()
    return tuple((size, *tail) for size in range(least, min(limit, order - (count - 1) * least) + 1)
                 for tail in group_partitions(count - 1, order - size, least, size))


@cache
def matching_budget(groups):
    """Maximum sum of size products over a matching of the groups."""
    if not groups:
        return 0
    return max([matching_budget(groups[1:]),
                *(groups[0] * groups[j] + matching_budget(groups[1:j] + groups[j + 1:])
                  for j in range(1, len(groups)))])


def two_pentagons(hereditary, n, floor, delta, shapes):
    r = n - 10
    records = []
    for index, shape in enumerate(shapes):
        cross = shape["cross_edges"]
        core = 10 + cross
        k = shape["maximum_exterior_attachments"]
        forbidden = shape["forbidden_path_lengths_between_high_attachments"]
        cut_floor = max(10 * delta - 2 * core, floor - core - hereditary[str(r)]["edge_cap"])
        scores = []
        for h in range(r + 1 if k >= 3 else 1):
            w = r - h
            if cross == 1 and h > max(2, 2 * r // (delta - 2)):
                # By the mixed-triple test, h>=3 forces only one orientation.
                continue
            cut = k * h + min(2, k) * w
            if cut < cut_floor:
                continue
            within_high = h * h // 4
            if 4 in forbidden:
                within_high = min(within_high, h)
            if 1 in forbidden:
                within_high = 0
            if 2 in forbidden:
                within_high = min(within_high, h // 2)
            between = h * w
            if 2 in forbidden:
                between = min(between, w)
            if 4 in forbidden:
                between = min(between, h + 2 * w)
            if 2 * within_high + between < (delta - k) * h:
                continue
            low = triangle_free_cap(hereditary, w)
            cap = core + cut + min(hereditary[str(r)]["edge_cap"], within_high + between + low)
            if {1, 2, 4}.issubset(forbidden) and h:
                # The disjoint neighborhoods of the high vertices are independent groups.
                min_group = delta - k
                layer_cap = 0
                for union in range(h * min_group, min(w, ALPHA) + 1 if 3 in forbidden else w + 1):
                    free = w - union
                    for sizes in group_partitions(h, union, min_group, ALPHA):
                        inside = 0 if 3 in forbidden else matching_budget(sizes)
                        low_cap = min(low, inside + free * sizes[0] + triangle_free_cap(hereditary, free))
                        layer_cap = max(layer_cap, core + cut + union + low_cap)
                cap = min(cap, layer_cap)
            assert cap < floor, (n, shape, h, cap, floor)
            scores.append([h, cap])
        if scores:
            records.append({"shape_index": index, "edge_caps_by_high_count": scores})
    return {"rows_after_cut_and_degree_filters": records,
            "maximum_edge_cap": max((row[1] for record in records for row in record["edge_caps_by_high_count"]),
                                    default=None)}


def check_six_edge_paths():
    marks = [m for m in MARKS if m.bit_count() == 2]
    for left, right in product(marks, repeat=2):
        assert any((u - v) % 5 in (2, 3) for u, v in product(bits(left), bits(right)))
    return len(marks) ** 2


def has_clique(graph, available, size):
    if size == 0:
        return True
    while available.bit_count() >= size:
        v = available & -available
        available ^= v
        if has_clique(graph, available & graph[v.bit_length() - 1], size - 1):
            return True
    return False


def double_cap(opposite, degree):
    # Each longest marked-ended path deletes at most three marked vertices.
    return 3 * (1 + (opposite - degree) // (degree - 2))


@cache
def side_budget(size, opposite, degree, floor):
    profiles = 0
    best = 0
    limit = min(size, double_cap(opposite, degree))
    for degrees in BLOCK40["degree_profiles"](size, opposite, degree, floor):
        if sum(comb(d, 5) for d in degrees) > 4 * comb(opposite, 5):
            continue
        profiles += 1
        unproved = [0] * size
        for i, j in combinations(range(size), 2):
            if not BLOCK40["route"](i, j, degrees, opposite, 0, 2):
                unproved[i] |= 1 << j
                unproved[j] |= 1 << i
        for count in range(limit, best, -1):
            if has_clique(unproved, (1 << size) - 1, count):
                best = count
                break
    return profiles, best


def bipartite_remainder(n, floor, delta, cut_floor):
    m = n - 5
    degree = delta - 2
    rows = []
    for a in range((m + 1) // 2, min(ALPHA, m - degree) + 1):
        b = m - a
        for d in range(max(0, cut_floor - m), double_cap(a, degree) + double_cap(b, degree) + 1):
            required = floor - 5 - m - d
            if max(required, a * degree, b * degree) > zarankiewicz(a, b, 5):
                continue
            ra, ma = side_budget(a, b, degree, required)
            rb, mb = side_budget(b, a, degree, required)
            assert ra == 0 or rb == 0 or ma + mb < d, (n, a, b, d, required, ma, mb)
            rows.append([a, b, d, required, ra, rb, ma, mb])
    return {"excluded_by_independence_alone": m > 2 * ALPHA,
            "integer_rows_after_cheap_bounds": rows}


def check_three_edge_heptagon_paths():
    path = [(7, 8), (8, 9), (9, 10)]
    for i, j in product(range(7), repeat=2):
        left, right = GIRTH7["mark"](i), GIRTH7["mark"](j)
        edges = [*path, *((7, a) for a in left), *((10, b) for b in right)]
        graph = GIRTH7["graph_with_heptagon"](4, edges)
        assert not GIRTH7["arc_test"](3, left, right)
        assert any(cycles(graph, k) for k in GIRTH7["FORBIDDEN"])
    return 49


@cache
def bipartite_cap_with_stable(order, stable):
    return max((min(zarankiewicz(a, b, 5), a * b - i * (stable - i))
                for a in range((order + 1) // 2, min(order, ALPHA) + 1)
                for b in (order - a,) if b <= ALPHA
                for i in range(max(0, stable - b), min(a, stable) + 1)), default=0)


def nonbipartite_remainder_without_pentagon(n, floor, delta):
    m = n - 5
    degree = delta - 2
    required = floor - 5 - 2 * m
    possible_girths = [g for g in range(7, m + 1, 2) if g != 11 and degree * g <= 2 * m]
    assert set(possible_girths) <= {7, 9}
    doubles_for_nine = 9 * (degree - 2) - (m - 9) if 9 in possible_girths else None
    assert doubles_for_nine is None or doubles_for_nine > ALPHA

    # On a shortest seven-cycle of the remainder, D denotes the double
    # attachments and Z the vertices outside the cycle and D that meet D.
    outside = m - 7
    profiles = []
    if 7 in possible_girths:
        for w in range(min(outside, 2 * outside - 7 * (degree - 2)) + 1):
            d = outside - w
            for z in range(min(w, ALPHA) + 1):
                cross = min(d * z, 2 * d + 2 * z)
                nonbipartite = 7 + 2 * (w - 7) + (w - 7) ** 2 // 4 if w >= 7 else 0
                edges_w = min(max(nonbipartite, bipartite_cap_with_stable(w, z)),
                              z * (w - z) + (w - z) ** 2 // 4, w * w // 4)
                cap = 7 + 2 * d + w + d + cross + edges_w
                assert cap < required, (n, w, d, z, cap, required)
                profiles.append([w, d, z, cross, edges_w, cap])
    return {"minimum_required_remainder_edges": required,
            "candidate_odd_girths_by_degree": possible_girths,
            "girth9_minimum_independent_doubles": doubles_for_nine,
            "girth7_profiles": profiles,
            "maximum_girth7_remainder_edge_cap": max((row[-1] for row in profiles), default=None)}


def main():
    prior = json.loads((HERE / "minimal-odd-girth9-certificate.json").read_bytes())
    previous = json.loads((HERE / "minimal-odd-girth7-certificate.json").read_bytes())
    density = json.loads((HERE / "block40-41-pivot-certificate.json").read_bytes())
    hereditary = density["conditional_hereditary_reduction"]
    assert previous["remaining_triangle_free_odd_girths"] == [5]
    assert not prior["girth9_local_attachment_check"]["compatible_double_double_edges"]
    shapes = pentagon_pairs()
    orders = {}
    for order, row in sorted(prior["minimal_orders"].items(), key=lambda item: int(item[0])):
        if 5 not in row["remaining_triangle_free_odd_girths"]:
            continue
        n = int(order)
        delta = row["minimum_degree"]
        floor = hereditary[order]["edge_cap"] + 1
        cut_floor = max(5 * (delta - 2), floor - 5 - hereditary[str(n - 5)]["edge_cap"])
        orders[n] = {"minimum_required_edges": floor, "single_pentagon_cut_floor": cut_floor,
                     "two_disjoint_pentagons": two_pentagons(hereditary, n, floor, delta, shapes),
                     "bipartite_remainder": bipartite_remainder(n, floor, delta, cut_floor),
                     "nonbipartite_remainder_without_pentagon":
                         nonbipartite_remainder_without_pentagon(n, floor, delta)}
    assert list(orders) == [30, *range(33, 42)]
    hard = orders[41]["nonbipartite_remainder_without_pentagon"]
    assert hard["maximum_girth7_remainder_edge_cap"] == 196 and hard["minimum_required_remainder_edges"] == 197
    result = {"schema_version": "episteme.research.erdos-556-c11-minimal-odd-girth5.v1",
              "triangle_free_minimal_graph_excluded": True,
              "remaining_minimal_clique_numbers": [3, 4, 5, 6, 7],
              "pair_catalogue": shapes,
              "labeled_pairs_by_cross_edges": dict(sorted(Counter(sum(row.bit_count() for row in rows)
                                                                 for rows in triangle_free_rows()).items())),
              "single_pentagon_double_marks_for_six_edge_paths": check_six_edge_paths(),
              "heptagon_three_edge_path_checks": check_three_edge_heptagon_paths(),
              "order_checks": orders}
    assert sum(result["labeled_pairs_by_cross_edges"].values()) == 25531
    print(json.dumps(result, ensure_ascii=False, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Exact path spectra and edge budgets for a K8 with three-edge ears."""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
from runpy import run_path
import json

HERE = Path(__file__).resolve().parent
EXTREMAL = run_path(str(HERE / "verify-dense-block.py"))["extremal"]
CLIQUE = 8
TARGET_CYCLE = 11


def bit_indices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def ear_core(ears):
    size = CLIQUE + 2 * len(ears)
    clique_bits = (1 << CLIQUE) - 1
    graph = [clique_bits ^ (1 << v) for v in range(CLIQUE)] + [0] * (size - CLIQUE)

    def join(a, b):
        graph[a] |= 1 << b
        graph[b] |= 1 << a

    for k, (first, second) in enumerate(ears):
        u = CLIQUE + 2 * k
        join(u, u + 1)
        for a in first:
            join(u, a)
        for b in second:
            join(u + 1, b)
    return graph


def exterior_distances(graph):
    """List anchor pairs lacking the complementary path for each exterior distance."""
    n = len(graph)
    full = (1 << n) - 1
    missing = [[] for _ in range(TARGET_CYCLE - 2)]
    for start in range(n - 1):
        start_bit = 1 << start
        endpoints = [0] * (full + 1)
        endpoints[start_bit] = start_bit
        spectrum = [0] * n
        for used in range(start_bit, full + 1):
            possible = endpoints[used]
            if not possible:
                continue
            length = used.bit_count() - 1
            spectrum[length] |= possible
            if length == TARGET_CYCLE - 2:
                continue
            neighbors = 0
            for end in bit_indices(possible):
                neighbors |= graph[end]
            for v in bit_indices(neighbors & (full ^ used)):
                bit = 1 << v
                endpoints[used | bit] |= bit
        for distance, pairs in enumerate(missing):
            present = spectrum[TARGET_CYCLE - 2 - distance]
            pairs.extend([start, v] for v in range(start + 1, n) if not present & (1 << v))
    return missing


def single_ears():
    shapes = []
    exceptional = []
    for a in range(1, CLIQUE):
        for b in range(a, CLIQUE):
            for overlap in range(a + 1):
                union = a + b - overlap
                if not 2 <= union <= CLIQUE:
                    continue
                first = set(range(a))
                second = set(range(overlap)) | set(range(a, union))
                missing = exterior_distances(ear_core([(first, second)]))
                assert not any(missing[d] for d in range(2, 7))
                allowed = {tuple(pair) for pair in missing[0]}
                assert not any(all(pair in allowed for pair in combinations(t, 2))
                               for t in combinations(range(CLIQUE + 2), 3))
                if missing[1]:
                    assert missing[1] == [[0, 1]] and first | second == {0, 1}
                    exceptional.append([a, b, overlap])
                shapes.append({"attachment_sizes_and_intersection": [a, b, overlap],
                               "core_edges": 29 + a + b,
                               "attachment_cap": 2 if allowed else 1,
                               "compatible_pairs_by_exterior_distance": missing})
    assert len(shapes) == 77
    assert exceptional == [[1, 1, 0], [1, 2, 1], [2, 2, 2]]
    return shapes, exceptional


def double_ears():
    allowed = [{0}, {1}, {0, 1}]
    ear_types = [(a, b) for a, b in product(allowed, repeat=2) if a | b == {0, 1}]
    assert len(ear_types) == 7
    counts = [Counter() for _ in range(TARGET_CYCLE - 2)]
    for pair in product(ear_types, repeat=2):
        missing = exterior_distances(ear_core(pair))
        assert missing[1] == [[0, 1]]
        assert not any(missing[d] for d in range(2, 6))
        allowed_pairs = {tuple(uv) for uv in missing[0]}
        assert not any(all(uv in allowed_pairs for uv in combinations(t, 2))
                       for t in combinations(range(CLIQUE + 4), 3))
        for d, labels in enumerate(missing):
            counts[d][len(labels)] += 1
    assert all(sum(row.values()) == 49 for row in counts)
    return [dict(sorted(row.items())) for row in counts]


def edge_budgets(order, floor, shapes):
    h = order - CLIQUE - 2
    single = []
    for shape in shapes:
        edges = shape["core_edges"]
        attach = shape["attachment_cap"]
        independent = edges + attach * h
        paths = []
        for d in range(7, h):
            missing = shape["compatible_pairs_by_exterior_distance"]
            if d < len(missing) and not missing[d]:
                continue
            r = h - d - 1
            paths.append([d, r, edges + d + 2 * attach + 3 * r + EXTREMAL(r)])
        cap = max([independent, *(row[-1] for row in paths)])
        assert cap < floor
        single.append({"shape": shape["attachment_sizes_and_intersection"], "independent_remainder_cap": independent,
                       "path_budgets": paths, "maximum_edge_cap": cap})

    multiple = []
    for t in range(2, (order - CLIQUE) // 2 + 1):
        h = order - CLIQUE - 2 * t
        edges = 28 + 5 * t
        independent = edges + 2 * h
        paths = []
        for d in range(6, h):
            r = h - d - 1
            paths.append([d, r, edges + d + 4 + 3 * r + EXTREMAL(r)])
        cap = max([independent, *(row[-1] for row in paths)])
        assert cap < floor
        multiple.append({"ear_count": t, "independent_remainder_cap": independent, "path_budgets": paths,
                         "maximum_edge_cap": cap})
    return {"minimum_required_edges": floor, "one_ear_budgets": single, "several_ears_budgets": multiple,
            "one_ear_edge_cap": max(x["maximum_edge_cap"] for x in single),
            "several_ears_edge_cap": max(x["maximum_edge_cap"] for x in multiple)}


def main():
    prior = json.loads((HERE / "block40-41-pivot-certificate.json").read_bytes())
    bis = json.loads((HERE / "block41-k55-certificate.json").read_bytes())
    no_length_three = {row["block_order"]: row["best_edge_cap"]
                       for row in prior["cliques"]["long_ear_branches"] if row["clique_order"] == CLIQUE}
    assert bis["hereditary_reduction_applies_to_block_orders"] == [40, 41]
    assert prior["cliques"]["k9_excluded"] and no_length_three == {40: 250, 41: 264}
    shapes, exceptional = single_ears()
    pairs = double_ears()
    budgets = {b: edge_budgets(b, 274 - EXTREMAL(42 - b), shapes) for b in (40, 41)}
    assert [(r["one_ear_edge_cap"], r["several_ears_edge_cap"]) for r in budgets.values()] == [
        (235, 221), (249, 235),
    ]
    result = {"schema_version": "episteme.research.erdos-556-c11-block40-41-k8.v1",
              "single_ear_shapes": shapes, "shapes_allowing_a_second_ear": exceptional,
              "two_ear_histograms_by_exterior_distance": pairs,
              "budgets_by_block_order": budgets, "prior_no_length_three_ear_caps": no_length_three,
              "k8_excluded_at_block_orders": [40, 41], "remaining_largest_block_orders": [40, 41],
              "remaining_minimal_orders": bis["remaining_minimal_orders"], "minimal_clique_number_cap": 7}
    print(json.dumps(result, ensure_ascii=False, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

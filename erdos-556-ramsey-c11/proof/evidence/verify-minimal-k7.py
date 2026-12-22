#!/usr/bin/env python3
"""Check the hereditary cut and ten-vertex ear cores for the K7 branch."""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path
from runpy import run_path
import json

HERE = Path(__file__).resolve().parent
PATHS = run_path(str(HERE / "verify-block40-41-k8.py"))
bits = PATHS["bit_indices"]
paths_missing = PATHS["exterior_distances"]
CLIQUE = 7
CORE = 10
FULL = (1 << CORE) - 1


def ear_cores():
    """One representative per ordered interior path and clique-mask multiset."""
    clique_bits = (1 << CLIQUE) - 1
    for marks in combinations_with_replacement(range(8), CLIQUE):
        neighbors = [{i for i, m in enumerate(marks) if m & (1 << j)} for j in range(3)]
        left, mid, right = neighbors
        if not left or not right or len(left | right) < 2 or any(len(s) >= 7 for s in neighbors):
            continue
        if len(left & mid) >= 6 or len(mid & right) >= 6:
            continue
        for chord in (False, True):
            if chord and (len(left & right) >= 6 or len(left & mid & right) >= 5):
                continue
            graph = [clique_bits ^ (1 << i) for i in range(CLIQUE)] + [0] * 3
            for u in range(CLIQUE, CORE):
                for v in neighbors[u - CLIQUE]:
                    graph[u] |= 1 << v
                    graph[v] |= 1 << u
            for u, v in ((7, 8), (8, 9), (7, 9))[:2 + chord]:
                graph[u] |= 1 << v
                graph[v] |= 1 << u
            yield marks, chord, graph


def attachment_caps(missing):
    compatible = [1 << label for label in range(CORE)]
    for u, v in missing[0]:
        compatible[u] |= 1 << v
        compatible[v] |= 1 << u
    caps = [1] * CORE
    for profile in range(1, FULL + 1):
        labels = tuple(bits(profile))
        if all(compatible[i] & profile == profile for i in labels):
            for i in labels:
                caps[i] = max(caps[i], len(labels))
    return caps


def separated_pairs(missing):
    separated = [FULL ^ (1 << i) for i in range(CORE)]
    for u, v in missing[0] + missing[1] + missing[2]:
        separated[u] &= ~(1 << v)
        separated[v] &= ~(1 << u)
    return separated


def separated_budget(graph, caps, separated, degree):
    weights = [degree + 1 - cap if neighbors.bit_count() < degree else 0
               for neighbors, cap in zip(graph, caps, strict=True)]

    @cache
    def best(available):
        if not available:
            return 0, 0
        first = available & -available
        v = first.bit_length() - 1
        rest = available ^ first
        if not weights[v]:
            return best(rest)
        value, labels = best(rest & separated[v])
        return max(best(rest), (value + weights[v], labels | first))

    value, labels = best(FULL)
    return value, list(bits(labels))


def order_budgets(hereditary, orders):
    budgets = {}
    for n in orders:
        data = hereditary[str(n)]
        degree = data["minimum_degree_of_minimal_counterexample"]
        edges = data["edge_cap"] + 1
        outside = n - CLIQUE
        cut_floor = max(CLIQUE * (degree - CLIQUE + 1),
                        edges - hereditary[str(outside)]["edge_cap"] - 21)
        # With no four-edge ear, |Z| >= (delta-2)|D|.  Thus the cut is
        # at most outside - (delta-7)|D|, even when three-edge ears exist.
        assert degree - 6 >= 3 and degree - 7 > 0
        assert all(outside - (degree - 7) * d < cut_floor for d in range(outside + 1))

        # At n=29, enlarge the complement of the ear core from 19 to 20.
        core_incident_floor = edges - hereditary[str(max(20, n - CORE))]["edge_cap"]
        budgets[n] = {"minimum_degree": degree, "clique_exterior_order": outside,
                      "clique_cut_floor": cut_floor, "clique_cut_cap_without_length4_ear": outside,
                      "ear_core_exterior_order": n - CORE, "ear_core_incident_edge_floor": core_incident_floor,
                      "excluded_by_incident_budget": 0, "excluded_by_separated_neighborhoods": 0,
                      "minimum_neighborhood_gap": None}
    return budgets


def main():
    prior = json.loads((HERE / "minimal-odd-girth5-certificate.json").read_bytes())
    clique = json.loads((HERE / "block40-41-k8-certificate.json").read_bytes())
    density = json.loads((HERE / "block40-41-pivot-certificate.json").read_bytes())
    assert prior["remaining_minimal_clique_numbers"] == [3, 4, 5, 6, 7]
    assert clique["minimal_clique_number_cap"] == 7
    orders = clique["remaining_minimal_orders"]
    budgets = order_budgets(density["conditional_hereditary_reduction"], orders)
    caps_histogram = Counter()
    comparisons = []
    for marks, chord, graph in ear_cores():
        missing = paths_missing(graph)
        caps = attachment_caps(missing)
        attach = max(caps)
        caps_histogram[attach] += 1
        internal = sum(row.bit_count() for row in graph) // 2
        tested = {}
        separated = None
        degree_budgets = {}
        for n, budget in budgets.items():
            exterior = budget["ear_core_exterior_order"]
            cap = internal + attach * exterior
            if cap < budget["ear_core_incident_edge_floor"]:
                budget["excluded_by_incident_budget"] += 1
                continue
            if separated is None:
                separated = separated_pairs(missing)
            degree = budget["minimum_degree"]
            if degree not in degree_budgets:
                degree_budgets[degree] = separated_budget(graph, caps, separated, degree)
            lower, labels = degree_budgets[degree]
            assert lower > exterior, (n, marks, chord, internal, caps, lower, exterior)
            gap = lower - exterior
            old_gap = budget["minimum_neighborhood_gap"]
            budget["minimum_neighborhood_gap"] = gap if old_gap is None else min(old_gap, gap)
            budget["excluded_by_separated_neighborhoods"] += 1
            tested[n] = [cap, lower, labels]
        if tested:
            comparisons.append({"clique_vertex_masks": marks, "interior_chord": chord,
                                "edges_in_core": internal, "label_attachment_caps": caps,
                                "separated_neighborhood_checks": tested})
    assert caps_histogram == {1: 4949, 2: 658, 3: 86}
    assert all(r["excluded_by_incident_budget"] + r["excluded_by_separated_neighborhoods"] == 5693
               for r in budgets.values())
    print(json.dumps({"schema_version": "episteme.research.erdos-556-c11-minimal-k7.v1",
                      "k7_excluded_in_minimal_graph": True,
                      "remaining_minimal_clique_numbers": [3, 4, 5, 6],
                      "core_count": sum(caps_histogram.values()),
                      "attachment_cap_histogram": dict(caps_histogram),
                      "per_order_budgets": budgets,
                      "comparison_row_columns": ["incident_edge_cap", "required_exterior_vertices", "separated_labels"],
                      "cores_requiring_separated_neighborhoods": comparisons},
                     ensure_ascii=False, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

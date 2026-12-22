"""Replay the integer and finite graph checks for C11-BLOCK39-LIFTS.md."""

from collections import defaultdict
from functools import cache
from itertools import combinations, product
from math import comb
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
CORE_ORDER = 7
ORDER = 15


def short_model_edges(order, forbidden_length, centres):
    return comb(forbidden_length - centres, 2) + centres * (
        order - forbidden_length + centres
    )


def twins(graph, u, v):
    return not ((graph[u] ^ graph[v]) & ~((1 << u) | (1 << v)))


def has_long_path(graph, start, end):
    """Test for a simple path with at least nine edges."""
    available = ((1 << len(graph)) - 1) ^ (1 << start) ^ (1 << end)

    def visit(current, remaining, length):
        if length >= 8 and graph[current] & (1 << end):
            return True
        if length + remaining.bit_count() < 8:
            return False
        choices = graph[current] & remaining
        while choices:
            bit = choices & -choices
            choices ^= bit
            if visit(bit.bit_length() - 1, remaining ^ bit, length + 1):
                return True
        return False

    return visit(start, available, 0)


def short_neighbourhoods(graph, minimum, maximum):
    """Use one neighbourhood per multiplicity vector in the twin classes."""
    classes = []
    for v in range(len(graph)):
        for cell in classes:
            u = cell[0]
            if (u < CORE_ORDER) == (v < CORE_ORDER) and twins(graph, u, v):
                cell.append(v)
                break
        else:
            classes.append([v])

    @cache
    def closes_long_cycle(u, v):
        return has_long_path(graph, u, v)

    for counts in product(*(range(min(len(cell), maximum) + 1) for cell in classes)):
        if minimum <= sum(counts) <= maximum:
            neighbours = tuple(v for cell, count in zip(classes, counts) for v in cell[:count])
            if not any(closes_long_cycle(u, v) for u, v in combinations(neighbours, 2)):
                yield neighbours


@cache
def canonical(graph):
    """Canonical adjacency with a distinguished initial clique."""
    def search(cells):
        while True:
            refined = []
            masks = [sum(1 << v for v in cell) for cell in cells]
            for cell in cells:
                parts = defaultdict(list)
                for v in cell:
                    degrees = tuple((graph[v] & mask).bit_count() for mask in masks)
                    parts[degrees].append(v)
                refined.extend(tuple(parts[key]) for key in sorted(parts))
            if len(refined) == len(cells):
                break
            cells = refined

        unresolved = [
            i for i, cell in enumerate(refined)
            if any(not twins(graph, cell[0], v) for v in cell[1:])
        ]
        if not unresolved:
            vertices = tuple(v for cell in refined for v in cell)
            return tuple(
                sum(1 << j for j, v in enumerate(vertices) if graph[u] & (1 << v))
                for u in vertices
            )

        i = min(unresolved, key=lambda index: len(refined[index]))
        cell = refined[i]
        representatives = []
        for v in cell:
            if not any(twins(graph, v, w) for w in representatives):
                representatives.append(v)
        return min(
            search(refined[:i] + [(v,), tuple(w for w in cell if w != v)] + refined[i + 1:])
            for v in representatives
        )

    return search([tuple(range(CORE_ORDER)), tuple(range(CORE_ORDER, len(graph)))])


def edge_count(graph):
    return sum(mask.bit_count() for mask in graph) // 2


def enumerate_nonempty_six_core():
    clique_edges = comb(CORE_ORDER, 2)
    clique = tuple(((1 << CORE_ORDER) - 1) ^ (1 << v) for v in range(CORE_ORDER))
    states = {clique}
    levels = []
    for n in range(CORE_ORDER, ORDER):
        minimum_edges = clique_edges + 4 * (n + 1 - CORE_ORDER) - 2
        children = set()
        for graph in states:
            minimum = minimum_edges - edge_count(graph)
            for neighbours in short_neighbourhoods(graph, minimum, 4):
                mask = sum(1 << v for v in neighbours)
                child = tuple(
                    bits | ((1 << n) if mask & (1 << v) else 0)
                    for v, bits in enumerate(graph)
                ) + (mask,)
                children.add(canonical(child))
        states = children
        levels.append({"order": n + 1, "states_with_marked_core": len(states)})

    # The five final supergraphs all embed into H_(15,11,4).
    witnesses = []
    for graph in sorted(states):
        outside = graph[CORE_ORDER:]
        union = 0
        for neighbours in outside:
            assert neighbours < 1 << CORE_ORDER
            union |= neighbours
        assert union.bit_count() <= 4
        witnesses.append({
            "adjacency_masks": graph,
            "edges": edge_count(graph),
            "exterior_neighbourhood_union_mask": union,
        })
    return {"levels": levels, "final_supergraphs": witnesses}


def hall_limits():
    """Required cross-edge defects for a Hall failure along an ordered centre path."""
    rows = []
    centre_intervals = tuple((u, u + 1) for u in range(4))
    for kind, eligible_count in (("I-I", 8), ("A-I", 9)):
        interval_sets = (
            [tuple(edge for i, edge in enumerate(centre_intervals) if i != chord)
             for chord in range(4)]
            if kind == "I-I" else [centre_intervals]
        )
        for intervals in interval_sets:
            bounds = []
            for quantity in range(1, len(intervals) + 1):
                cover_sizes = []
                for edges in combinations(intervals, quantity):
                    covers = (
                        k for k in range(1, 6)
                        if any(
                            all(u in subset or v in subset for u, v in edges)
                            for subset in combinations(range(5), k)
                        )
                    )
                    cover_sizes.append(next(covers))
                bounds.append((eligible_count - quantity + 1) * min(cover_sizes))
            assert bounds == ([8, 7, 12] if kind == "I-I" else [9, 8, 14, 12])
            rows.append({
                "endpoints": kind,
                "intervals_requiring_connectors": intervals,
                "minimum_cross_defects_for_Hall_failure": bounds,
            })
    return rows


def main():
    previous = json.loads((HERE / "block39-reduction-certificate.json").read_bytes())
    triples = previous["residual_edge_count_triples_at_17_16_15"]
    expected = [[62, 56, 51], [62, 57, 52], [62, 57, 53], [63, 57, 52]]
    assert triples == expected
    caps = {str(k): {str(a): short_model_edges(ORDER, k, a) for a in choices}
            for k, choices in ((10, (2, 4)), (11, (2, 3, 4, 5)))}
    assert caps == {"10": {"2": 42, "4": 51}, "11": {"2": 48, "3": 49, "4": 53, "5": 60}}

    scenarios = []
    for e17, e16, e15 in triples:
        dx, dy = e16 - e15, e17 - e16
        incidences = []
        for xy in (0, 1):
            if dx + xy >= dy:
                incidences.append({"xy": xy, "attachments_to_H15": dx + dy - xy})
        assert incidences
        assert dx == 5 or (dx, dy, e15) == (4, 5, 53)
        cross_defects = 0 if dy == 6 else min(60 - e15, dx if dx == 5 else 10)
        assert e15 > 50
        scenarios.append({
            "edge_counts_17_16_15": [e17, e16, e15],
            "minimum_degrees_16_17": [dx, dy],
            "degree_floor_15": max(dx - 1, dy - 2),
            "possible_reattachment_incidence": incidences,
            "H_15_11_5_maximum_cross_defects": cross_defects,
            "excluded_circumferences": list(range(3, 10)),
            "excluded_spanning_models": ["H_15_11_4", "H_15_11_5"],
        })
    assert [row["H_15_11_5_maximum_cross_defects"] for row in scenarios] == [0, 5, 7, 0]

    # Explicit length-nine path for a pair of exterior vertices of H_(15,11,4).
    path = ["i1", "a1", "i3", "a2", "c1", "c2", "a3", "i4", "a4", "i2"]
    assert len(set(path)) == len(path) == 10
    assert all(
        u[0] == "a" or v[0] == "a" or u[0] == v[0] == "c"
        for u, v in zip(path, path[1:])
    )

    core_caps = {str(size): comb(size, 2) + (ORDER - size) * (11 - size)
                 for size in range(7, 10)}
    assert core_caps == {"7": 53, "8": 49, "9": 48}
    enumeration = enumerate_nonempty_six_core()
    assert [level["states_with_marked_core"] for level in enumeration["levels"]] == [
        3, 31, 724, 5, 5, 5, 5, 5,
    ]
    assert len(enumeration["final_supergraphs"]) == 5
    certificate = {
        "schema_version": "episteme.research.erdos-556.c11-block39-lifts.v1",
        "block_order": 39,
        "short_model_edge_caps": caps,
        "reattachment_scenarios": scenarios,
        "H_15_11_4_exterior_pair_path": path,
        "H_15_11_5_Hall_limits": hall_limits(),
        "saturated_nonempty_six_core_edge_caps": core_caps,
        "saturated_nonempty_six_core_enumeration": enumeration,
        "residual": {
            "order": ORDER,
            "edges": [51, 52, 53],
            "circumference": 10,
            "saturated_six_core_empty": True,
            "remaining_edge_count_triples_at_17_16_15": triples,
            "status": "OPEN",
        },
    }
    print(json.dumps(certificate, ensure_ascii=False, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

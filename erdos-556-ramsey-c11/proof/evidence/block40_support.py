"""Exact block-40 thresholds, bipartite path checks and K6,6 exclusion.

The definitions below are taken from the frozen block-40 checkers.
The proof of the dense-core thresholds and the two-layer cut appear in LEMMAS.md.
"""
from functools import cache
from itertools import permutations
import json
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent


READ_DENSE = json.loads((HERE / "block38-closure-certificate.json").read_bytes())


DENSE_FLOORS = {
    int(order): edges
    for order, edges in READ_DENSE["bipartite_eight_core"]["bipartite_retained_edge_floors"].items()
}


def brandt(order):
    return (order - 1) ** 2 // 4 + 1


def degree_profiles(size, opposite, degree, floor):
    """Minimal sorted degree lists under the coordinatewise lower bounds."""
    def visit(left, remaining, limit, prefix):
        if left == 0:
            if remaining == 0:
                yield prefix
            return
        smallest = max(degree, (remaining + left - 1) // left)
        largest = min(limit, remaining - degree * (left - 1))
        for candidate in range(smallest, largest + 1):
            yield from visit(left - 1, remaining - candidate, candidate, prefix + (candidate,))

    yield from visit(size, max(floor, size * degree), opposite, ())


@cache
def ordered_route(first, last, interior, opposite, reserve):
    for between in permutations(interior):
        vertices = (first, *between, last)
        lower = sorted(u + v - opposite - reserve for u, v in zip(vertices, vertices[1:]))
        if all(count >= index for index, count in enumerate(lower, 1)):
            return True
    return False


def route(i, j, degrees, opposite, reserve, interior_count):
    interior = tuple(d for k, d in enumerate(degrees) if k not in (i, j))[:interior_count]
    return len(interior) == interior_count and ordered_route(
        degrees[i], degrees[j], interior, opposite, reserve
    )


DENSE = run_path(str(HERE / "verify-dense-block.py"))

def complete_six_core():
    """Exclude an induced K6,6 in the ambient block using both attachment layers."""
    dense_floors = DENSE_FLOORS
    extremal = DENSE["extremal"]

    def closes_complement(n, edges):
        return edges > extremal(n) or (
            edges > max(5 * (n - 1), brandt(n)) and edges >= dense_floors.get(n, edges + 1)
        )

    first_layer = []
    for k in range(6):
        lower = 273 - 36 - 28 - 5 * k
        assert closes_complement(28, lower)
        first_layer.append([k, lower])
    second_layer = []
    for k in range(6, 17):
        enlarged, rest = 12 + k, 28 - k
        for left in range(k + 1):
            right = k - left
            a, b = 6 + left, 6 + right
            if max(a, b) > 15:
                continue
            edge_cap = min(a * b, dense_floors.get(enlarged, a * b + 1) - 1)
            lower = 273 - edge_cap - rest - (28 - enlarged) * max(left, right)
            assert closes_complement(rest, lower), (k, a, b, lower)
            second_layer.append([k, a, b, edge_cap, rest, lower])
    return {"initial_complement_thresholds": first_layer,
            "second_layer_complement_thresholds": second_layer, "excluded": True}



BLOCK_ORDER = 40
EDGE_FLOOR = 273


def parts(order, degree, maximum=16):
    for left in range((order + 1) // 2, min(maximum, order - degree) + 1):
        yield left, order - left



def short_paths(left, right, degree, edges):
    defect = left * right - edges
    has_three = defect < (degree - 1) ** 2
    has_two = all(max(2 * degree - size, size - defect) >= 1 for size in (left, right))
    complete = right == degree and edges == left * right
    return complete or has_two, complete or has_three



def cut_cap(order, side, target, edges, extremal):
    outside = BLOCK_ORDER - order
    return edges + outside + (target - order - 1) * (side - 1) + extremal(outside)



def dense_cores(previous):
    extremal = previous["extremal"]
    dense = READ_DENSE["bipartite_eight_core"]
    routes = []
    for row in dense["path_profiles"]:
        order = row["order"]
        left, right = row["parts"]
        lower = row["edge_floor"]
        assert lower == DENSE_FLOORS[order]
        if left == 16 or order >= 29:
            continue
        defect = left * right - lower
        if order <= 22:
            assert all(short_paths(left, right, 8, lower))
        if order <= 18 and defect < 4:
            target = {16: 22, 17: 23, 18: 24}[order]
            assert cut_cap(order, left, target, left * right, extremal) < EDGE_FLOOR
            routes.append([order, left, right, target, "3–9"])
        elif order <= 22:
            assert cut_cap(order, left, 25, left * right, extremal) < EDGE_FLOOR
            routes.append([order, left, right, 25, "4–9"])
        elif order <= 24:
            assert short_paths(left, right, 8, lower)[1]
            assert cut_cap(order, left, 28, left * right, extremal) < EDGE_FLOOR
            routes.append([order, left, right, 28, "5–9"])
        else:
            assert cut_cap(order, left, 29, left * right, extremal) < EDGE_FLOOR
            routes.append([order, left, right, 29, "6–9"])

    progresses = []
    for order in (22, 23, 24):
        for left, right in parts(order, 8, 15):
            if order >= 23:
                assert cut_cap(order, left, 28, left * right, extremal) < EDGE_FLOOR
            if order == 22:
                # Exactly six vertices with multiple attachments to the K8,8.
                outside = BLOCK_ORDER - order
                new_neighbour_cap = left - 8
                assert left * right + outside + (27 - order) * new_neighbour_cap + extremal(outside) < EDGE_FLOOR
            progresses.append([order, left, right, 28])
    assert cut_cap(16, 8, 22, 64, extremal) < EDGE_FLOOR
    for order in range(25, 29):
        assert all(cut_cap(order, left, 29, left * right, extremal) < EDGE_FLOOR
                   for left, right in parts(order, 8, 15))
    assert all(cut_cap(28, left, 29, left * right, extremal) < EDGE_FLOOR
               for left, right in parts(28, 8, 15))
    return {"retained_edge_floors": DENSE_FLOORS, "initial_routes": routes,
            "intermediate_routes_to_28": progresses}


"""Contrôler les attaches et les voisinages du triangle à l'ordre 45."""

from functools import cache
from itertools import combinations, product
import json
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
PRIOR = run_path(str(ROOT / "verifier-c13-k3-ordre45-cordes-fixees.py"))
RAW = PRIOR["RAW"]
FLOOR = RAW["FLOOR"]


def route_lengths(adjacency):
    lengths = [[0] * len(adjacency) for _ in adjacency]

    def visit(start, last, seen, length):
        lengths[start][last] |= 1 << length
        if length < 12:
            for vertex in adjacency[last]:
                if not seen & (1 << vertex):
                    visit(start, vertex, seen | (1 << vertex), length + 1)

    for root in range(len(adjacency)):
        visit(root, root, 1 << root, 0)
    return lengths


@cache
def anchor_routes(p, a, c, left, right):
    first_anchor = p + 1
    anchors = range(first_anchor, first_anchor + 3)
    edges = [(i, i + 1) for i in range(p)]
    if a >= 0:
        edges.append((a, p - c))
    edges.extend(combinations(anchors, 2))
    edges.extend((i, first_anchor + j)
                 for i, labels in ((0, left), (p, right)) for j in labels)
    adjacency = [set() for _ in range(p + 4)]
    for i, j in edges:
        adjacency[i].add(j)
        adjacency[j].add(i)
    lengths = route_lengths(adjacency)
    if any(lengths[i][j] & (1 << 12) for i, j in edges):
        return None

    blockers = [0] * len(adjacency)
    for i, j in combinations(range(len(adjacency)), 2):
        forbidden = bool(lengths[i][j] & (1 << 11))
        if j < first_anchor:
            forbidden |= 9 <= p - (j - i) + 2 < p
        elif i < first_anchor:
            dists = RAW["V"]["paths"](p, a, c)[i]
            for distances, labels in zip(dists, (left, right), strict=True):
                if any(first_anchor + label != j for label in labels):
                    forbidden |= any(9 <= distance + 1 < p for distance in distances)
        if forbidden:
            blockers[i] |= 1 << j
            blockers[j] |= 1 << i

    @cache
    def maximum(mask):
        if not mask:
            return 0
        bit = mask & -mask
        position = bit.bit_length() - 1
        return max(maximum(mask ^ bit), 1 + maximum(mask & ~(bit | blockers[position])))

    def capacity(anchor_count):
        cap = 0
        for chosen in combinations(anchors, anchor_count):
            allowed = (1 << first_anchor) - 1
            for vertex in chosen:
                allowed &= ~blockers[vertex]
            cap = max(cap, anchor_count + maximum(allowed))
        return cap

    light = max(capacity(0), capacity(1))
    marked = capacity(2)

    def supports(size, anchor_counts):
        return [
            support for support in combinations(range(len(adjacency)), size)
            if sum(i >= first_anchor for i in support) in anchor_counts
            and all(not blockers[i] & (1 << j) for i, j in combinations(support, 2))
        ]

    def compatible(first, second):
        return tuple(
            any(all(not lengths[i][j] & (1 << required) for i, j in product(s, t))
                for s, t in product(first, second))
            for required in (10, 9)
        )

    light_supports = supports(light, (0, 1))
    marked_supports = supports(marked, (2,))
    a_caps = compatible(light_supports, light_supports)
    b_caps = compatible(marked_supports, marked_supports)
    cross_caps = compatible(light_supports, marked_supports)
    union = tuple(x or y or z for x, y, z in zip(a_caps, b_caps, cross_caps, strict=True))
    return light, marked, a_caps, b_caps, union


def induced_edge_cap(q, selected, paths):
    allows_edge, allows_two = paths
    if not selected or (allows_edge and allows_two):
        return RAW["rest"](3, q)
    if not allows_two:
        incident = q if allows_edge else q - selected
    else:
        incident = selected * (q - selected)
    return RAW["rest"](3, q - selected) + incident


def remainder_cap(q, marks, light_cap, marked_cap, light_paths, marked_paths, union_paths):
    light = q - marks
    base = light * (light_cap - 1) + marks * (marked_cap - 1)
    global_cap = RAW["rest"](3, q)
    return max(base + i + j + min(
        global_cap,
        induced_edge_cap(q, i, light_paths),
        induced_edge_cap(q, j, marked_paths),
        induced_edge_cap(q, i + j, union_paths),
    ) for i, j in product(range(light + 1), range(marks + 1)))


def case_ceiling(p, marks, a, c, left_multiple, right_multiple):
    chords = PRIOR["ceiling"](p, a, c)
    if chords is None:
        return None
    q = 41 - p
    fixed = 3 + p + chords + RAW["V"]["clique_incidence"](3, p, a, c, left_multiple, right_multiple)
    _, ends, _ = RAW["geometry"](p, a, c)
    route_cap = -1
    for left, right in ends:
        if (len(left) == 2, len(right) == 2) != (left_multiple, right_multiple):
            continue
        budgets = anchor_routes(p, a, c, left, right)
        if budgets is not None:
            route_cap = max(route_cap, remainder_cap(q, marks, *budgets))
    if route_cap < 0:
        return None
    previous = RAW["V"]["remainder_ceiling"](3, p, a, c, q, marks, left_multiple, right_multiple)
    bound = fixed + min(route_cap, previous)
    if bound >= FLOOR and RAW["excludes_profile"](
        3, p, a, c, marks, q - marks, left_multiple, right_multiple, FLOOR - fixed
    ):
        return FLOOR - 1
    return bound


def verify():
    candidates = [[11, n] for n in (*range(15), *range(20, 26))] + [[13, 0], [13, 1]]
    rows = []
    for p, marks in candidates:
        ceilings = [
            value for skip in range(-1, 8)
            for ((a, c), (left, right)) in product(PRIOR["offsets"](skip), product((False, True), repeat=2))
            if (value := case_ceiling(p, marks, a, c, left, right)) is not None
        ]
        rows.append(dict(length=p, marks=marks, ceiling=max(ceilings, default=0)))
    return dict(
        authored_by="EPISTEME", block_order=45, clique=3, floor=FLOOR,
        excluded=[row for row in rows if row["ceiling"] < FLOOR],
        remaining=[row for row in rows if row["ceiling"] >= FLOOR],
    )


if __name__ == "__main__":
    print(json.dumps(verify(), ensure_ascii=False, indent=2))


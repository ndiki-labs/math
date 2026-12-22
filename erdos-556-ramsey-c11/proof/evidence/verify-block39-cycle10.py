"""Replay the C10-anchored classification and both reattachments for block 39."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import shlex
import subprocess


HERE = Path(__file__).resolve().parent
CYCLE_ORDER = 10
EXTERIOR_ORDER = 5
CYCLE_MASK = (1 << CYCLE_ORDER) - 1
EXTERIOR_PAIRS = tuple(combinations(range(EXTERIOR_ORDER), 2))
EXTERIOR_PERMUTATIONS = tuple(permutations(range(EXTERIOR_ORDER)))
CHORDS = tuple(
    (u, v) for u, v in combinations(range(CYCLE_ORDER), 2)
    if v - u not in (1, CYCLE_ORDER - 1)
)
CHORD_MASK = (1 << len(CHORDS)) - 1


def vertices(mask):
    while mask:
        bit = mask & -mask
        mask ^= bit
        yield bit.bit_length() - 1


def cycle_distance(u, v):
    difference = abs(u - v)
    return min(difference, CYCLE_ORDER - difference)


CONTACTS = {
    mask: tuple(vertices(mask))
    for mask in range(CYCLE_MASK + 1)
    if not mask & (((mask << 1) | (mask >> (CYCLE_ORDER - 1))) & CYCLE_MASK)
}
DIHEDRAL_CONTACTS = {
    mask: tuple(
        sum(1 << ((sign * v + shift) % CYCLE_ORDER) for v in neighbours)
        for sign in (-1, 1)
        for shift in range(CYCLE_ORDER)
    )
    for mask, neighbours in CONTACTS.items()
}


def exterior_graphs():
    """Enumerate one labelled representative of each graph on five vertices."""
    for edge_mask in range(1 << len(EXTERIOR_PAIRS)):
        adj = [0] * EXTERIOR_ORDER
        for i in vertices(edge_mask):
            u, v = EXTERIOR_PAIRS[i]
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        graph = tuple(adj)
        images = [
            tuple(sum(1 << j for j, v in enumerate(perm) if adj[u] & (1 << v))
                  for u in perm)
            for perm in EXTERIOR_PERMUTATIONS
        ]
        if graph == min(images):
            automorphisms = tuple(
                perm for perm, image in zip(EXTERIOR_PERMUTATIONS, images)
                if image == graph
            )
            yield graph, automorphisms


def exterior_path_lengths(graph):
    longest = [[-1] * EXTERIOR_ORDER for _ in graph]

    def visit(start, end, used, length):
        longest[start][end] = max(longest[start][end], length)
        for nxt in vertices(graph[end] & ~used):
            visit(start, nxt, used | (1 << nxt), length + 1)

    for start in range(EXTERIOR_ORDER):
        visit(start, start, 1 << start, 0)
    return longest


def chord_forbidden_masks():
    """A chord is forbidden if the base cycle with it supplies a long ear closure."""
    blocked = [[[0] * CYCLE_ORDER for _ in range(CYCLE_ORDER)]
               for _ in range(EXTERIOR_ORDER)]
    for i, (u, v) in enumerate(CHORDS):
        adj = [
            (1 << ((a - 1) % CYCLE_ORDER)) | (1 << ((a + 1) % CYCLE_ORDER))
            for a in range(CYCLE_ORDER)
        ]
        adj[u] |= 1 << v
        adj[v] |= 1 << u

        def visit(start, end, used, length):
            for ear_interior_length in range(max(0, 9 - length), EXTERIOR_ORDER):
                blocked[ear_interior_length][start][end] |= 1 << i
            for nxt in vertices(adj[end] & ~used):
                visit(start, nxt, used | (1 << nxt), length + 1)

        for start in range(CYCLE_ORDER):
            visit(start, start, 1 << start, 0)
    return blocked


BLOCKED = chord_forbidden_masks()


@cache
def compatible(length, first, second):
    return all(u == v or cycle_distance(u, v) >= length + 2
               for u in CONTACTS[first] for v in CONTACTS[second])


@cache
def forbidden_chords(length, first, second):
    mask = 0
    for u in CONTACTS[first]:
        for v in CONTACTS[second]:
            if u != v:
                mask |= BLOCKED[length][u][v]
    return mask


def canonical_contacts(stack, automorphisms):
    return not any(
        tuple(DIHEDRAL_CONTACTS[stack[j]][action] for j in perm) < stack
        for perm in automorphisms for action in range(2 * CYCLE_ORDER)
        if DIHEDRAL_CONTACTS[stack[perm[0]]][action] <= stack[0]
    )


def enumerate_profiles(graphs, minimum_edges, exterior_min_degree):
    """Profiles of the outside graph, contacts, and chords still available."""
    for graph, automorphisms in graphs:
        longest = exterior_path_lengths(graph)
        degrees = tuple(mask.bit_count() for mask in graph)
        outside_edges = sum(degrees) // 2
        options = tuple(
            tuple(mask for mask in CONTACTS if mask.bit_count() + degree >= exterior_min_degree)
            for degree in degrees
        )
        initial = tuple(mask for mask in options[0] if mask == min(DIHEDRAL_CONTACTS[mask]))

        def visit(pools, stack, cross_edges, forbidden):
            available = CHORD_MASK ^ forbidden
            edge_cap = CYCLE_ORDER + outside_edges + cross_edges + available.bit_count()
            edge_cap += sum(max(pool, key=int.bit_count).bit_count() for pool in pools)
            if edge_cap < minimum_edges:
                return
            if not pools:
                if exterior_min_degree == 3 and all(
                    mask.bit_count() + degree >= 4 for mask, degree in zip(stack, degrees)
                ):
                    return  # Covered by the first enumeration.
                for v in range(EXTERIOR_ORDER):
                    union = 0
                    for w, reaches in enumerate(longest[v]):
                        if reaches >= 0:
                            union |= stack[w]
                    if union.bit_count() < 2:
                        return
                if canonical_contacts(stack, automorphisms):
                    yield (minimum_edges, *graph, *stack, available)
                return

            index = len(stack)
            for chosen in pools[0]:
                filtered = []
                for other, pool in enumerate(pools[1:], index + 1):
                    length = longest[index][other]
                    keep = (tuple(mask for mask in pool if compatible(length, chosen, mask))
                            if length >= 0 else pool)
                    if not keep:
                        break
                    filtered.append(keep)
                else:
                    next_forbidden = forbidden | forbidden_chords(0, chosen, chosen)
                    for other, earlier in enumerate(stack):
                        length = longest[other][index]
                        if length >= 0:
                            next_forbidden |= forbidden_chords(length, earlier, chosen)
                    yield from visit(filtered, stack + (chosen,),
                                     cross_edges + chosen.bit_count(), next_forbidden)

        yield from visit((initial, *options[1:]), (), 0, 0)


def main():
    predecessor = json.loads((HERE / "block39-lifts-certificate.json").read_bytes())
    triples = predecessor["residual"]["remaining_edge_count_triples_at_17_16_15"]
    assert triples == [[62, 56, 51], [62, 57, 52], [62, 57, 53], [63, 57, 52]]
    graphs = tuple(exterior_graphs())
    assert len(graphs) == 34 and len(CHORDS) == 35
    profiles = [*enumerate_profiles(graphs, 51, 4), *enumerate_profiles(graphs, 53, 3)]
    counts = Counter(row[0] for row in profiles)
    assert counts == {51: 64, 53: 680}, counts

    source = HERE / "verify-block39-cycle10.cpp"
    with TemporaryDirectory(prefix="block39-cycle10-") as tmp:
        executable = Path(tmp) / "check"
        compiler = shlex.split(os.environ.get("CXX", "c++"))
        subprocess.run([*compiler, "-O3", "-std=c++17", str(source), "-o", str(executable)], check=True)
        inputs = [*triples, *profiles]
        rows = "".join(" ".join(map(str, row)) + "\n" for row in inputs)
        result = subprocess.run([str(executable)], input=rows, text=True, check=True,
                                stdout=subprocess.PIPE)
    checks = json.loads(result.stdout)
    assert checks["profiles_checked"] == len(profiles)
    assert checks["retained_rests_with_distinguished_cycle"] == 174
    for row, triple, expected_rests in zip(checks["reattachment_checks"], triples, (156, 18, 0, 18)):
        assert row["edge_counts_17_16_15"] == triple and row["eligible_rests"] == expected_rests
        assert row["first_reattachments_without_C11"] == row["joint_reattachments_without_C11"] == 0
    print(json.dumps({
        "schema_version": "episteme.research.erdos-556.c11-block39-cycle10.v1",
        "excluded_block_order": 39,
        "remaining_largest_block_orders": [40, 41],
        "fixed_cycle_order": CYCLE_ORDER,
        "exterior_unlabelled_graphs": len(graphs),
        "profiles_with_exterior_minimum_degree_at_least_four": counts[51],
        "profiles_with_some_exterior_vertex_of_degree_three": counts[53],
        **checks,
    }, ensure_ascii=False, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

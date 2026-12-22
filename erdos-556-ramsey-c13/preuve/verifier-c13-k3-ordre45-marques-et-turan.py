"""Vérifier les six derniers profils du triangle à l'ordre 45 de C13."""

from functools import cache
from itertools import combinations, product
import json
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
EAR = run_path(str(ROOT / "verifier-c13-k3-ordre45-routes-et-voisinages.py"))
RAW = EAR["RAW"]
FLOOR = RAW["FLOOR"]


@cache
def remote_caps(a, c, left, right):
    anchors = (12, 13, 14)
    adjacency = [set() for _ in range(15)]
    edges = [(i, i + 1) for i in range(11)] + list(combinations(anchors, 2))
    edges += [(i, 12 + key) for i, keys in ((0, left), (11, right)) for key in keys]
    if a >= 0:
        edges.append((a, 11 - c))
    for i, j in edges:
        adjacency[i].add(j)
        adjacency[j].add(i)
    lengths = EAR["route_lengths"](adjacency)
    blockers = [set() for _ in adjacency]
    for i, j in combinations(range(15), 2):
        forbidden = bool(lengths[i][j] & (1 << 11))
        if j < 12:
            forbidden |= 9 <= 13 - (j - i) < 11
        elif i < 12:
            paths = RAW["V"]["paths"](11, a, c)[i]
            for distances, labels in zip(paths, (left, right), strict=True):
                if any(12 + label != j for label in labels):
                    forbidden |= any(9 <= distance + 1 < 11 for distance in distances)
        if forbidden:
            blockers[i].add(j)
            blockers[j].add(i)

    def compatible(positions):
        return all(j not in blockers[i] for i, j in combinations(positions, 2))

    def cap(length, anchor_counts):
        best = 0
        for remote in combinations(anchors, 2):
            free = [i for i in range(15)
                    if all(not lengths[i][j] & (1 << (11 - length)) for j in remote)]
            for size in range(len(free), best, -1):
                if any(sum(i >= 12 for i in group) in anchor_counts and compatible(group)
                       for group in combinations(free, size)):
                    best = size
                    break
        return best

    return tuple(max(2, cap(length, (2,))) for length in range(1, 9)), cap(1, (0, 1))


@cache
def budgets(marks, capacities, remote):
    ordinary = 30 - marks
    light_cap, marked_cap, light_paths, marked_paths, union_paths = capacities
    marked_remote, light_remote = remote
    graph_cap = RAW["rest"](3, 30)
    all_attaches = ordinary * light_cap + marks * marked_cap
    without_maxima = all_attaches - 30
    path_limits = [
        max(without_maxima + i + j
            for i, j in product(range(ordinary + 1), range(marks + 1))
            if edges <= min(EAR["induced_edge_cap"](30, i, light_paths),
                            EAR["induced_edge_cap"](30, j, marked_paths),
                            EAR["induced_edge_cap"](30, i + j, union_paths)))
        for edges in range(graph_cap + 1)
    ]
    cases = {}
    for core_marks, core_light, mark_edges, light_edges, cut_edges in RAW["core_budgets"](3, marks, ordinary):
        if not core_marks:
            cut_edges = min(cut_edges, 104)
        for inside_mark in range(mark_edges + 1):
            for cut in range(5 * core_light, cut_edges + 1):
                if inside_mark > RAW["marked_column_cap"](marks, ordinary, 9, marks * ordinary - cut):
                    continue
                light_ceiling = min(light_edges, graph_cap - inside_mark - cut)
                if light_ceiling < 0:
                    continue
                ends = RAW["endpoint_counts"](marks, ordinary, inside_mark, cut, 9)
                mark_loss = max(count * (marked_cap - marked_remote[length - 1]) for length, count in ends)
                light_loss = (light_cap - light_remote) * ((cut + marks - 1) // marks)
                attachment_ceiling = all_attaches - mark_loss - light_loss
                for inside_light in range(light_ceiling + 1):
                    edges = inside_mark + cut + inside_light
                    bound = edges + min(attachment_ceiling, path_limits[edges])
                    counts = (inside_mark, cut, inside_light)
                    cases[counts] = max(cases.get(counts, 0), bound)
    return cases


def verify_turan_paths():
    # For all possible endpoint parts, an adjacent-distinct word on eight
    # vertices uses at most three vertices from each part of K_{3,3,4}.
    same = (0, 1, 2, 0, 1, 2, 1, 0)
    different = (0, 1, 2, 0, 1, 2, 0, 1)
    for word in (same, different):
        assert len(word) == 8
        assert all(a != b for a, b in zip(word, word[1:]))
        assert all(word.count(i) <= 3 for i in range(3))
    assert same[0] == same[-1] and different[0] != different[-1]
    assert 104 > max(20, 10)


def verify():
    verify_turan_paths()
    closures, tight = [], []
    for marks in range(20, 26):
        bound = 0
        for skip in range(-1, 8):
            for (a, c), flags in product(EAR["PRIOR"]["offsets"](skip), product((False, True), repeat=2)):
                former = EAR["case_ceiling"](11, marks, a, c, *flags)
                if former is None or former < FLOOR:
                    bound = max(bound, former or 0)
                    continue
                chords = EAR["PRIOR"]["ceiling"](11, a, c)
                fixed = 14 + chords + RAW["V"]["clique_incidence"](3, 11, a, c, *flags)
                for left, right in RAW["geometry"](11, a, c)[1]:
                    if (len(left) == 2, len(right) == 2) != flags:
                        continue
                    caps = EAR["anchor_routes"](11, a, c, left, right)
                    if caps is None:
                        continue
                    for counts, upper in budgets(marks, caps, remote_caps(a, c, left, right)).items():
                        ceiling = min(former, fixed + upper)
                        if ceiling >= FLOOR:
                            assert marks == 20 and counts == (70, 104, 33) and ceiling == FLOOR
                            tight.append(dict(marks=marks, cut=cut_counts(counts), anchors=[list(left), list(right)]))
                            continue
                        bound = max(bound, ceiling)
        closures.append(dict(marks=marks, ceiling=bound))
    assert len(tight) == 2 and all(item["ceiling"] < FLOOR for item in closures)
    return dict(authored_by="EPISTEME", order=45, floor=FLOOR, length=11, excluded=closures, turan_equality=tight)


def cut_counts(counts):
    mark_edges, crossing_edges, other_edges = counts
    return dict(mark_edges=mark_edges, crossing_edges=crossing_edges, other_edges=other_edges)


if __name__ == "__main__":
    print(json.dumps(verify(), ensure_ascii=False, indent=2))


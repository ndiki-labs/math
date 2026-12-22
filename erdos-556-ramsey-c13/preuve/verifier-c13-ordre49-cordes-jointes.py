"""Rejouer le triangle à l’ordre 49 avec deux cordes supplémentaires fixées."""

from functools import cache
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path
from sys import argv

ROOT = Path(__file__).parent
PRIOR = run_path(str(ROOT / "verifier-c13-ordre49-triangle-supports.py"))
BASE = PRIOR["BASE"]
ENGINE = PRIOR["ENGINE"]
pair_caps = PRIOR["pair_caps"]


def couple_chords(profile):
    source = profile.__globals__
    previous_paths = source["motif_paths"]
    previous_refine = source["refine_chords"]
    chord_options = source["chord_options"]
    @cache
    def chords_forbidden(length, chords):
        graph = [set() for _ in range(length + 1)]
        for i, j in (*zip(range(length), range(1, length+1), strict=True), *chords):
            graph[i].add(j)
            graph[j].add(i)
        paths = source["ROUTES"]["route_lengths"](graph)
        return (any(paths[i][j] & (1 << 12) for i, neighbours in enumerate(graph) for j in neighbours if i<j)
                or any(paths[0][length] & (1 << r) for r in range(9, length)))

    @cache
    def motif_paths(length, a, c, left, right, extra=None, contact=None):
        if extra and isinstance(extra[0], tuple):
            return previous_paths(length, a, c, left, right, None, (*extra, *(contact or ())))
        return previous_paths(length, a, c, left, right, extra, contact)

    def refine(length, a, c, left, right, base, chords, other, remainder, floor, contacts=()):
        result = previous_refine(length, a, c, left, right, base, chords, other, remainder, floor, contacts)
        if result is not None or a < 0 or base + 1 + other >= floor:
            return result
        first = a, length - c
        options = chord_options(length, a, c)
        latest = base + 1 + other
        for edge in options:
            caps = pair_caps(length, a, c, left, right, edge, contacts)
            if caps is None:
                continue
            incidence = ENGINE["ear_incidence"](length, a, c, left, right, edge, contacts)
            if incidence >= 0:
                bound = min(base, 3 + length + incidence) + 2 + remainder(caps)
                if bound >= floor:
                    return None
                latest = max(latest, bound)
        for edges in combinations(options, 2):
            chosen = first, *edges
            if chords_forbidden(length, chosen):
                continue
            caps = pair_caps(length, a, c, left, right, edges, contacts)
            if caps is None:
                continue
            incidence = ENGINE["ear_incidence"](length, a, c, left, right, edges, contacts)
            if incidence < 0:
                continue
            count = 3 + sum(not chords_forbidden(length, (*chosen, edge))
                            for edge in options if edge not in edges)
            bound = min(base, 3 + length + incidence) + min(chords, count) + remainder(caps)
            if bound >= floor:
                return None
            latest = max(latest, bound)
        return latest

    ENGINE.update(motif_paths=motif_paths, refine_chords=refine)
    source.update(motif_paths=motif_paths, refine_chords=refine)



def verify(marks_to_replay):
    data = json.loads((ROOT / "certificat-c13-ordre49-triangle-hauts-supports.json").read_bytes())
    ENGINE.update(pair_caps=pair_caps, bound_cleaned_sides=PRIOR["bound_cleaned_sides"],
                  cap_from_common_neighbours=PRIOR["common_neighbours"], remainder_budget=PRIOR["remainder_budget"],
                  COMMON_NEIGHBOURS=True, CHECK_SQUARE=False)
    profile = BASE["configure"](3)
    couple_chords(profile)
    excluded, residual = [], []
    for row in data["residual"]:
        marks = row["marked"]
        if marks_to_replay and marks not in marks_to_replay:
            continue
        assert row["length"] == 11
        ENGINE["CHECK_SQUARE"] = marks <= 1
        ENGINE["remainder_budget"].cache_clear()
        ENGINE["anchored_cap"].cache_clear()
        ENGINE["cap_with_prescribed_paths"].cache_clear()
        ceiling = profile(49, 11, marks, 392, depth=8, mark_credits=True)
        if ceiling is None:
            residual.append(row)
        else:
            assert ceiling < 392
            excluded.append(dict(**row, ceiling=ceiling))
    return dict(authored_by="EPISTEME", order=49, clique=3, floor=392,
                excluded=excluded, residual=residual)


if __name__ == "__main__":
    print(json.dumps(verify(tuple(map(int, argv[1:]))), ensure_ascii=False, indent=2))

"""Rejouer les quatre derniers profils des cliques K4 et K5 à l’ordre 46."""

from functools import cache
import json
from math import comb
from pathlib import Path
from runpy import run_path
from sys import argv

ROOT = Path(__file__).parent
CUT = run_path(str(ROOT / "verifier-c13-ordre46-coupe-coeur-vide.py"))
EAR = CUT["EAR"]
ORDER, FLOOR = CUT["BASE"]["ORDER"], CUT["FLOOR"]
MARKS = CUT["PRIOR"]["PREVIOUS"]["PREVIOUS"]


@cache
def rest_cap(clique, size):
    short = EAR["short_circumference"](clique, size)
    return min(CUT["rest"](clique, size), max(size * size // 4, short))


@cache
def core_caps(clique, marked, light):
    return tuple(
        (core_marks, core_light, inside_marks, min(inside_light, rest_cap(clique, light)), crossing)
        for core_marks, core_light, inside_marks, inside_light, crossing
        in CUT["cut_budgets"](clique, marked, light)
    )


@cache
def column_cap(marked, light, threshold, defects):
    ceiling = CUT["marked_column_cap"](marked, light, threshold, defects)
    if marked == 24 and threshold == 7 and marked * light - defects > 4 * light:
        return min(64, ceiling)
    return ceiling


def verify_structural_thresholds():
    bound = MARKS["marked_path_cap"]
    assert max(bound(5, left, 7) + bound(5, 24 - left, 7) for left in range(1, 24)) < 65
    stability = max(comb(9 - t, 2) + t * (25 - 9 + t) for t in (2, 3))
    assert 65 + 24 > stability
    assert 3 + 3 * 21 == 66
    assert 21 - 1 - 2 >= 2


def verify(previous):
    verify_structural_thresholds()
    assert previous["order"] == ORDER and previous["floor"] == FLOOR
    # Le vérificateur est chargé dans un espace de noms isolé pour ce rejeu.
    # On y raccorde les trois bornes supplémentaires sans modifier les sources historiques.
    namespace = CUT["excludes_with_cut"].__wrapped__.__globals__
    namespace.update(rest=rest_cap, cut_budgets=core_caps, marked_column_cap=column_cap)
    rows = []
    for family in previous["results"]:
        clique = family["clique"]
        if clique == 3:
            rows.append(dict(clique=clique, excluded=[], residual=family["residual"]))
            continue
        excluded = []
        for profile in family["residual"]:
            upper = CUT["profile_cap"](clique, profile["length"], profile["marked"])
            assert upper is not None and upper < FLOOR, (clique, profile)
            excluded.append(dict(length=profile["length"], marked=profile["marked"], ceiling=upper))
        rows.append(dict(clique=clique, excluded=excluded, residual=[]))
    assert [(len(row["excluded"]), len(row["residual"])) for row in rows] == [(0, 39), (1, 0), (3, 0)]
    return dict(authored_by="EPISTEME", order=ORDER, floor=FLOOR, results=rows)


if __name__ == "__main__":
    print(json.dumps(verify(json.loads(Path(argv[1]).read_bytes())), ensure_ascii=False, indent=2))

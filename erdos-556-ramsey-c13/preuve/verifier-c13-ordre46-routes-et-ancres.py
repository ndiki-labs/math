"""Rejouer les budgets des petites cliques de C13 à l’ordre 46."""

from itertools import product
import json
from math import comb
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
ROUTES = run_path(str(ROOT / "verifier-c13-k3-ordre45-routes-et-voisinages.py"))
RAW, CHORDS = ROUTES["RAW"], ROUTES["PRIOR"]
EAR = RAW["V"]
ORDER = 46
FLOOR = 392 - comb(50 - ORDER, 2)


def triangle_remainder(length, size, marked, left_skip, right_skip, flags):
    _, ends, _ = RAW["geometry"](length, left_skip, right_skip)
    return max(
        (
            ROUTES["remainder_cap"](size, marked, *limits)
            for left, right in ends
            if (len(left) == 2, len(right) == 2) == flags
            if (limits := ROUTES["anchor_routes"](length, left_skip, right_skip, left, right)) is not None
        ),
        default=None,
    )


def profile_cap(clique, length, size, marked):
    threshold = 12 - clique
    exclusions = RAW["excludes_profile"] if clique == 3 else RAW["PREVIOUS"]["excludes_profile"]
    ceiling = 0
    for skip in range(-1, 11 - clique):
        shapes = CHORDS["offsets"](skip)
        for (a, c), flags in product(shapes, product((False, True), repeat=2)):
            if clique == 3:
                chords = CHORDS["ceiling"](length, a, c)
            else:
                chords = EAR["chords"](length, threshold, skip)
            if chords is None:
                continue
            fixed = comb(clique, 2) + length + chords + EAR["clique_incidence"](clique, length, a, c, *flags)
            cap = fixed + EAR["remainder_ceiling"](clique, length, a, c, size, marked, *flags)
            if cap >= FLOOR and clique == 3:
                remainder = triangle_remainder(length, size, marked, a, c, flags)
                if remainder is None:
                    continue
                cap = min(cap, fixed + remainder)
            if cap >= FLOOR and size >= 8:
                if exclusions(clique, length, a, c, marked, size - marked, *flags, FLOOR - fixed):
                    cap = FLOOR - 1
            ceiling = max(ceiling, cap)
            if ceiling >= FLOOR:
                # Un profil ouvert possède au moins une branche au plafond non concluant.
                return ceiling
    return ceiling


def verify_clique(clique):
    excluded, residual = [], []
    for length in range(11, ORDER - clique):
        _, candidates = EAR["ear_ceiling"](ORDER, clique, length)
        size = ORDER - clique - length - 1
        for marked, _ in candidates:
            ceiling = profile_cap(clique, length, size, marked)
            item = dict(length=length, marked=marked, ceiling=ceiling)
            (excluded if ceiling < FLOOR else residual).append(item)
    return dict(clique=clique, excluded=excluded, residual=residual)


def verify():
    rows = [verify_clique(clique) for clique in (3, 4, 5)]
    assert [(len(row["excluded"]), len(row["residual"])) for row in rows] == [(45, 44), (49, 33), (43, 24)]
    return dict(authored_by="EPISTEME", order=ORDER, floor=FLOOR, results=rows)


if __name__ == "__main__":
    print(json.dumps(verify(), ensure_ascii=False, indent=2))

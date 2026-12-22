"""Calcul exact du témoin, des budgets de blocs et du registre terminal."""

from collections import Counter
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parent
PROOF = ROOT / "preuve"
TERMINAL_STAGES = (
    "certificat-c13-48-triangle-49-k5-retours.json",
    "certificat-c13-ordre49-marque-fixee.json",
    "certificat-c13-ordre49-triangle-hauts-supports.json",
    "certificat-c13-ordre49-triangle-cordes-jointes.json",
    "certificat-c13-ordre49-ancre-commune.json",
    "certificat-c13-ordre49-cordes-par-groupes.json",
)


def read(path):
    return json.loads(path.read_bytes())


def witness():
    vertices = list(product(range(2), range(2), range(1, 13)))
    edges = Counter()
    for (i, j, _), (x, y, _) in combinations(vertices, 2):
        colour = "bleu" if i != x else "vert" if j != y else "rouge"
        edges[colour] += 1
    assert len(vertices) == 48
    assert edges == {"rouge": 264, "vert": 288, "bleu": 576}
    assert sum(edges.values()) == comb(48, 2)
    return {
        "ordre": len(vertices),
        "aretes": dict(sorted(edges.items())),
        "composantes": {"bleu": ["K24,24"], "vert": ["K12,12"] * 2, "rouge": ["K12"] * 4},
        "borne_inferieure": 49,
    }


def profile_key(row):
    return row["length"], row["marked"]


def terminal_steps(floor):
    initial = read(PROOF / "certificat-c13-ordres48-49-budgets.json")
    remaining = {row["clique"]: {profile_key(entry) for entry in row["residual"]}
                 for row in initial["cliques"] if row["order"] == 49}
    counts = {clique: len(profiles) for clique, profiles in remaining.items()}
    assert counts == {3: 127, 4: 35, 5: 9}
    steps = []
    for source in TERMINAL_STAGES:
        value = read(PROOF / source)
        for stage in value.get("cliques", [value]):
            if stage["order"] != 49:
                continue
            clique = stage["clique"]
            for row in stage["excluded"]:
                assert row["ceiling"] < floor
                remaining[clique].remove(profile_key(row))
            assert remaining[clique] == {profile_key(row) for row in stage["residual"]}
            steps.append({
                "source": source,
                "clique": clique,
                "exclus": len(stage["excluded"]),
                "restants": len(remaining[clique]),
            })
    assert not any(remaining.values())
    last_profiles = []
    for source in TERMINAL_STAGES[-2:]:
        stage = read(PROOF / source)
        row, = stage["excluded"]
        last_profiles.append({"longueur": row["length"], "marques": row["marked"],
                              "plafond": row["ceiling"]})
    assert last_profiles == [
        {"longueur": 11, "marques": 1, "plafond": 391},
        {"longueur": 11, "marques": 0, "plafond": 391},
    ]
    return {"initiaux": counts, "etapes": steps, "derniers_profils": last_profiles}


def certificate():
    total = comb(49, 2)
    floor = (total + 2) // 3
    assert floor == 392
    calculator = run_path(str(PROOF / "verifier-c13-dense-block.py"))
    result = calculator["certificate"]()
    assert json.loads(json.dumps(result)) == read(PROOF / "certificat-c13-dense-block.json")["replay"]
    max_small_blocks = calculator["budget"](48, 35)
    assert max_small_blocks == 378 < floor
    budgets = {str(order): floor - calculator["budget"](49 - order, 49) for order in range(36, 50)}
    assert [*budgets.values()] == [323, 325, 326, 337, 347, 356, 364, 371,
                                  377, 382, 386, 389, 391, 392]
    return {
        "schema_version": "episteme.research.erdos-556-c13-exact.v1",
        "authored_by": "EPISTEME",
        "longueur": 13,
        "temoin": witness(),
        "ordre_superieur": 49,
        "aretes_du_complet": total,
        "plancher_couleur_dense": floor,
        "plafond_blocs_au_plus_35": max_small_blocks,
        "planchers_du_bloc": budgets,
        "ordre_49": terminal_steps(floor),
    }


if __name__ == "__main__":
    print(json.dumps(certificate(), ensure_ascii=False, indent=2, sort_keys=True))

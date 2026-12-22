"""Rejoue les seuils du pontage et du retrait d'ordre 37."""
from itertools import product
import json
from math import comb
from pathlib import Path
from runpy import run_path


def certificate():
    prior = run_path(str(Path(__file__).with_name("verifier-c13-dense-block.py")))
    cap = prior["budget"](12, 49)
    cap_without_order12 = prior["budget"](12, 13, omit=(12,))
    need = (comb(49, 2) + 2) // 3
    at_equality = need - cap
    assert (cap, cap_without_order12) == (67, 59)
    assert at_equality == prior["brandt"](37) == 325
    assert comb(12, 2) + 1 == cap
    assert 2 * at_equality < 37 * 18
    remainder = at_equality - 17
    assert remainder > prior["brandt"](36) and remainder > 6 * 35

    sides = []
    for p in range(16, 19):
        q = 36 - p
        missing = p * q - remainder
        degree = p - missing
        assert missing <= 16 and degree >= 2
        sides.append(dict(sides=(p, q), missing_max=missing, degree_min=degree))

    reserve = [49 - order - 2 * (39 - order) for order in range(37, 40)]
    capacities = [
        sum(max(1, 12 - a - b) for a, b in product(left, right))
        for left, right in product(((4, 7), (5, 6)), repeat=2)
    ]
    assert max(capacities) == 7 < min(reserve)
    assert min(reserve) // 2 - 1 >= 3
    assert 7 + 4 + 2 == 8 + 3 + 2 == 10 + 3 == 13

    good_per_side_after_endpoints = 16 - 16 // 4 - 1
    assert good_per_side_after_endpoints == 11
    assert good_per_side_after_endpoints - 2 * 3 - 4 >= 1
    assert 16 - (16 - 5) == 5 < 2 * 4
    assert 16 - (16 - 2) < 4
    return dict(bipartite_reserve=reserve, bipartite_class_capacities=capacities,
                exterior_max=cap, exterior_without_order12_max=cap_without_order12,
                nonbipartite_equality=at_equality, remainder_edges_min=remainder,
                split_profiles=sides, good_per_side_after_endpoints=good_per_side_after_endpoints)


if __name__ == "__main__":
    print(json.dumps(certificate(), ensure_ascii=False, sort_keys=True, indent=2))

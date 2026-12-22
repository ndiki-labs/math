"""Close the two remaining marked-set profiles for K5 at order 43."""

from itertools import product
import json
from math import comb
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
PREVIOUS = run_path(str(ROOT / "verifier-c13-petites-cliques-retours-couples.py"))
V = PREVIOUS["V"]
rest, attach = (PREVIOUS[k] for k in ("rest", "attach"))


def impossible(marked, left_endpoint, right_endpoint, a, c, required):
    light = 26 - marked
    marked_base = attach(11, 7, a, c, (0,))

    def plain(returns):
        return V["plain_incidence"](11, 7, a, c, returns, left_endpoint, right_endpoint)

    plain_base = plain(())
    fixed = marked * (marked_base + 4) + light * plain_base
    mark_gain = {q: marked_base - attach(11, 7, a, c, (0, q)) for q in range(1, 7)}
    plain_gain = {q: plain_base - plain((q,)) for q in (1, 2, 3, 4)}
    core_mark_gain = marked_base - attach(11, 7, a, c, (0, 2, 4, 6))
    core_plain_gain = plain_base - plain((1, 3, 5, 7))
    edge_cap = rest(5, 26)
    for cm, cl, max_mark, max_plain, max_cut in PREVIOUS["core_budgets"](5, marked, light):
        for em in range(max_mark + 1):
            for cut in range(4 * cl, min(max_cut, edge_cap - em) + 1):
                defects = marked * light - cut
                subcut_defects = 3 * defects // light
                if marked - subcut_defects >= 5 and em > comb(subcut_defects // 3, 2):
                    continue
                plain_limit = 0 if marked - defects >= 5 else max_plain
                if light == 6 and cut > max(marked, light):
                    plain_limit = min(plain_limit, 12)
                low = max(0, required - fixed - em - cut)
                high = min(plain_limit, edge_cap - em - cut)
                if low > high:
                    continue
                endpoints = PREVIOUS["endpoint_counts"](marked, light, em, cut, 7)
                mark_credit = max(cm * core_mark_gain, max(count * mark_gain[q] for q, count in endpoints))
                first = ((cut + marked - 1) // marked) * plain_gain[1]
                for plain_edges in range(low, high + 1):
                    degree = PREVIOUS["light_core_degree"](5, marked, light, plain_edges, cut)
                    plain_credit = max(first, cl * core_plain_gain,
                                       max(max(0, degree - q + 2) * plain_gain[q] for q in (2, 3, 4)))
                    if fixed + em + cut + plain_edges - mark_credit - plain_credit >= required:
                        return False
    return True


def verify():
    floor = 392 - comb(50 - 43, 2)
    assert floor == 371
    profiles = []
    for marked in (20, 21):
        tested = 0
        for chord_weight in range(-1, 6):
            shapes = ([(-1, -1)] if chord_weight < 0 else
                      [(a, chord_weight - a) for a in range(chord_weight + 1)])
            for (a, c), (left, right) in product(shapes, product((False, True), repeat=2)):
                base = comb(5, 2) + 11 + V["chords"](11, 7, chord_weight)
                base += V["clique_incidence"](5, 11, a, c, left, right)
                old = V["remainder_ceiling"](5, 11, a, c, 26, marked, left, right)
                if base + old < floor:
                    continue
                assert impossible(marked, left, right, a, c, floor - base), (marked, a, c, left, right)
                tested += 1
        assert tested
        profiles.append(dict(length=11, marked=marked, tested_windows=tested, ceiling=floor-1))
    return dict(authored_by="EPISTEME", order=43, clique=5, floor=floor, profiles=profiles)


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))

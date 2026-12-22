"""Check the pentagon and K12 reductions without enumerating graphs."""
import json
from math import comb
from pathlib import Path
from runpy import run_path

PREVIOUS = run_path(str(Path(__file__).with_name('verifier-c13-7-5.py')))


def edge_cap(order):
    if order <= 12:
        return comb(order, 2)
    if order <= 21:
        return 66 + comb(order - 11, 2)
    return order * order // 4


def pentagon(order):
    required = 392 - comb(50 - order, 2)
    rest = order - 5
    minimum = required - 5 - 2 * rest
    frontier = [(rest, minimum, (5,))]
    long_cycle_margin = required
    survivors = []
    while frontier:
        w, floor, cycles = frontier.pop()
        if len(cycles) > 1:
            for cap in PREVIOUS['bipartite_budget'](w, floor, cycles):
                long_cycle_margin = min(long_cycle_margin, required - cap)
                assert cap < required, (order, cycles, cap)
        else:
            for a in range(w - 20, w // 2 + 1):
                b = w - a
                maximum_defects = a*b - floor
                if maximum_defects < 0:
                    continue
                loss_a = min((b-5)//2, 6)
                loss_b = min((a-5)//2, 6)
                assert min(a - maximum_defects//(loss_a+1),
                           b - maximum_defects//(loss_b+1)) >= 6
                for p in range(max(0, a-18), a+1):
                    for q in range(max(0, b-18), b+1):
                        first = p*(b-7)
                        second = q*(a-7)
                        defects_incident = max(first, second, first+second-p*q)
                        if defects_incident > maximum_defects:
                            continue
                        first_cut = max(a-p, 2 if a-p else 0) + 2*p
                        second_cut = max(b-q, 2 if b-q else 0) + 2*q
                        with_all = 5+a*b-defects_incident+first_cut+second_cut
                        if with_all < required:
                            continue
                        no_first = 5+a*b-defects_incident+2*p+second_cut
                        no_second = 5+a*b-defects_incident+first_cut+2*q
                        assert max(no_first, no_second) < required
                        good_defects = with_all - required
                        assert min(a-p, b-q) >= 17 and good_defects <= 10
                        survivors.append(dict(left=a, right=b, low_left=p, low_right=q,
                                              good_defects=good_defects,
                                              ambient_cap=with_all))
        for girth in range(cycles[-1], w+1, 2):
            if girth == 13 or floor > 2*w-girth+(w-girth)**2//4:
                continue
            left = w-girth
            frontier.append((left, floor-girth-2*left, cycles+(girth,)))
    assert survivors and long_cycle_margin > 0
    return dict(order=order, long_cycle_margin=long_cycle_margin, residual_cut_profiles=survivors)


def clique():
    rows = []
    for order in range(38, 50):
        outside = order - 12
        rest = outside - 12
        cap = 66 + outside - 10 + 11 + 3*rest + edge_cap(rest)
        required = 392 - comb(50-order, 2)
        assert cap < required
        rows.append(dict(order=order, ceiling=cap, required=required))
    return rows


if __name__ == '__main__':
    print(json.dumps(dict(pentagons=[pentagon(41), pentagon(42)], clique12=clique()), indent=2))

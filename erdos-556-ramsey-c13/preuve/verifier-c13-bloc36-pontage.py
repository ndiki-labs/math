"""Rejoue les témoins de cordes et les budgets du pontage à l'ordre 36."""
from itertools import product
import json
from math import comb
from pathlib import Path
from runpy import run_path


def edges(vertices, length, order):
    assert len(vertices) == len(set(vertices)) == length
    assert all(0 <= vertex < order for vertex in vertices)
    return {tuple(sorted((a, b))) for a, b in zip(vertices, vertices[1:] + vertices[:1])}


def verify_chords(witnesses):
    assert [row["order"] for row in witnesses["long_cycles"]] == list(range(15, 20))
    for row in witnesses["long_cycles"]:
        order = row["order"]
        cycle = row["opposite_cycle"]
        arcs = edges(cycle, 13, order)
        assert all(min(v - u, order - v + u) in (order - 13, order - 12) for u, v in arcs)
        rotations = [edges([(vertex + step) % order for vertex in cycle], 13, order)
                     for step in range(order)]
        assert not set.intersection(*rotations)

    assert [row["chord"] for row in witnesses["parity_chords"]] == [4, 6]
    base = edges(list(range(14)), 14, 14)
    stats = []
    for row in witnesses["parity_chords"]:
        assumed = base | {(0, row["chord"])}
        opposite = set()
        for step in row["opposite_steps"]:
            pair = tuple(step["edge"])
            assert pair not in assumed and pair not in opposite
            test = edges(step["cycle"], 13, 14)
            assert pair in test and test - {pair} <= assumed
            opposite.add(pair)
        cycles = [edges(cycle, 13, 14) for cycle in row["opposite_cycles"]]
        assert cycles and all(cycle <= opposite for cycle in cycles)
        exceptions = {tuple(trace["hole"]) for trace in row["exceptional_holes"]}
        assert exceptions == set.intersection(*cycles)
        for trace in row["exceptional_holes"]:
            known = [assumed.copy(), set()]
            hole = tuple(trace["hole"])
            assert hole not in known[0]
            for step in trace["steps"]:
                pair = tuple(step["edge"])
                colour = step["colour"]
                assert colour in (0, 1)
                assert pair != hole and pair not in (known[0] | known[1])
                test = edges(step["forbidden_cycle"], 13, 14)
                assert pair in test and test - {pair} <= known[1 - colour]
                known[colour].add(pair)
            assert edges(trace["cycle"], 13, 14) <= known[trace["colour"]]
        stats.append(dict(chord=row["chord"], exceptional_holes=len(exceptions),
                          implications=sum(len(trace["steps"]) for trace in row["exceptional_holes"])))
    return stats


def certificate():
    here = Path(__file__)
    witnesses = json.loads(here.with_name("c13-bloc36-temoins-cordes.json").read_bytes())
    stats = verify_chords(witnesses)
    prior = run_path(str(here.with_name("verifier-c13-dense-block.py")))
    kopylov = prior["kopylov"]
    graph_min = (comb(19, 2) - 1) // 2
    small_block_bounds = [kopylov(size, 13) + comb(20 - size, 2) for size in range(13, 18)]
    assert graph_min == 85 and max(small_block_bounds) == 84 and 4 * 18 < graph_min
    stability_rows = []
    for size in (18, 19):
        need = graph_min - comb(20 - size, 2)
        stability = max(5 * size - 12, 3 * size + 15)
        other_model = 2 * size + 33
        assert need > max(stability, other_model)
        stability_rows.append(dict(size=size, minimum=need, stability=stability, other_model=other_model))
    # These are the minimal size profiles after the stated removals.
    same_colour = []
    for witness_minimum, profiles in ((8, ((4, 7), (5, 6))), (10, ((3, 7), (4, 6), (5, 5)))):
        for a, b in product(profiles, ((5, 7), (6, 6))):
            cap = sum(max(1, 12 - x - y) for x, y in product(a, b))
            assert cap < witness_minimum
            same_colour.append(dict(a=a, b=b, cap=cap, witness_minimum=witness_minimum))
    assert [max(row["cap"] for row in same_colour if row["witness_minimum"] == count)
            for count in (8, 10)] == [6, 8]
    assert 11 - 3 == 8 and 11 - 1 == 10 and (8 + 1) // 2 - 1 >= 3
    assert 2 + 2 + 9 == 2 + 3 + 8 == 3 + 10 == 13
    return dict(long_witness_count=5, parity=stats, small_block_bounds=small_block_bounds,
                stability=stability_rows, same_colour=same_colour, witnesses_after_removals=8)


if __name__ == "__main__":
    print(json.dumps(certificate(), ensure_ascii=False, sort_keys=True, indent=2))

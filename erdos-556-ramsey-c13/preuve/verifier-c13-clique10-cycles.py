"""Check K10 attachment bounds and budgets for disjoint odd cycles."""

from hashlib import sha256
from itertools import combinations
import json
from math import comb
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
PREVIOUS = run_path(str(ROOT/'verifier-c13-clique11-pentagone.py'))
CYCLES = run_path(str(ROOT/'verifier-c13-7-5.py'))
BUDGET = PREVIOUS['budget']
EDGE_CAP = PREVIOUS['PREVIOUS']['edge_cap']


def clique_ten(order):
    exterior = order - 10
    short = 45 + 5 * exterior + 4 * 20 + 5
    # j counts multiple attachments on the two ends; light is the number
    # of vertices off the path with at most one attachment to the clique.
    long = max(10 * exterior - 55 + 7 * j + EDGE_CAP(light)
               - (5 + (j == 2)) * light
               for j in range(3) for light in range(exterior - 11))
    assert max(short, long) < BUDGET(order)
    return dict(order=order, stars_ceiling=short, long_path_ceiling=long, required=BUDGET(order))


def cycle_budget(cycles):
    pentagons = cycles.count(5)
    # Cuts of size ten between disjoint pentagons form a matching.
    loss = comb(pentagons, 2) - pentagons // 2
    return sum(cycles) + sum(min(2 * b, a * (b // 2)) for a, b in combinations(cycles, 2)) - loss


def terminal_budgets(left, right, defects, cycles):
    total = left + right
    outside = cycle_budget(cycles)
    # If the dense path argument cannot be used, keep the unconditional
    # bound of two edges from every remaining vertex to each removed cycle.
    loss_left, loss_right = (right - 5) // 2, (left - 5) // 2
    if (max(cycles) > 11 or min(loss_left, loss_right) < 0
            or min(left - defects // (loss_left + 1), right - defects // (loss_right + 1)) < 6):
        yield left * right + outside + 2 * total * len(cycles)
        return

    stable = CYCLES['stability'](cycles)
    for p in range(max(0, left + stable - 20), left + 1):
        for q in range(max(0, right + stable - 20), right + 1):
            first, second = p * (right // 2), q * (left // 2)
            missing = max(first, second, first + second - p * q)
            if missing <= defects:
                cut = total + p + q + (left - p == 1) + (right - q == 1)
                yield left * right - missing + outside + len(cycles) * cut


def disjoint_cycles(order):
    required = BUDGET(order)
    remaining = order - 5
    frontier = [(remaining, required - 5 - 2 * remaining, (5,))]
    admissible = {}
    excluded = []
    while frontier:
        size, lower, cycles = frontier.pop()
        if len(cycles) >= 2:
            candidates = []
            for left in range(max(0, size - 20), size // 2 + 1):
                right = size - left
                defects = left * right - lower
                if defects >= 0:
                    candidates.extend(terminal_budgets(left, right, defects, cycles))
            upper = max(candidates, default=0)
            if upper >= required:
                admissible[cycles] = upper
            elif upper:
                excluded.append(dict(cycle_lengths=cycles, ceiling=upper))
        for girth in range(cycles[-1], size + 1, 2):
            if girth == 13:
                continue
            rest = size - girth
            if lower <= girth + 2 * rest + rest ** 2 // 4:
                frontier.append((rest, lower - girth - 2 * rest, cycles + (girth,)))

    second_girths = sorted({cycles[1] for cycles in admissible})
    least_pentagons = min(cycles.count(5) for cycles in admissible)
    return dict(order=order, second_girths=second_girths, least_pentagons=least_pentagons,
                possible_sequences=len(admissible), excluded_sequences=excluded)


if __name__ == '__main__':
    cycles = [disjoint_cycles(order) for order in range(43, 50)]
    assert [row['second_girths'] for row in cycles] == [[5], [5], [5], [5], [5, 7], [5, 7], [5, 7, 9]]
    assert [row['least_pentagons'] for row in cycles[:4]] == [4, 2, 2, 2]
    print(json.dumps(dict(authored_by='EPISTEME', source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          clique_ten=[clique_ten(order) for order in range(38, 50)],
                          disjoint_cycles=cycles),indent=2))

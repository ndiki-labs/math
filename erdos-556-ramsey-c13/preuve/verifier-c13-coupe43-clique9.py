"""Check the order-43 pentagon budget and the long K9 attachment path."""

from hashlib import sha256
import json
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
PREVIOUS = run_path(str(ROOT/'verifier-c13-clique10-cycles.py'))
BUDGET = PREVIOUS['BUDGET']
EDGE_CAP = PREVIOUS['EDGE_CAP']
CYCLE_BUDGET = PREVIOUS['cycle_budget']
STABILITY = PREVIOUS['CYCLES']['stability']


def terminal_ceilings(left, right, defects, cycles):
    size = left + right
    outside = CYCLE_BUDGET(cycles)
    left_loss, right_loss = (right - 5) // 2, (left - 5) // 2
    if (max(cycles) > 11 or min(left_loss, right_loss) < 0
            or min(left - defects // (left_loss + 1), right - defects // (right_loss + 1)) < 6):
        yield left * right + outside + 2 * size * len(cycles)
        return

    stable = STABILITY(cycles)
    # A removed C11 may require a two-edge return, which needs the
    # earlier majority-degree threshold on both ends.
    required_left = right // 2 + 1 if max(cycles) == 11 else left_loss + 2
    required_right = left // 2 + 1 if max(cycles) == 11 else right_loss + 2
    for p in range(max(0, left + stable - 20), left + 1):
        for q in range(max(0, right + stable - 20), right + 1):
            first = p * (right - required_left + 1)
            second = q * (left - required_right + 1)
            missing = max(first, second, first + second - p * q)
            if missing <= defects:
                cut = size + p + q + (left - p == 1) + (right - q == 1)
                yield left * right - missing + outside + len(cycles) * cut


def order_43():
    order = 43
    required = BUDGET(order)
    previous = PREVIOUS['disjoint_cycles'](order)
    exhausted = {tuple(row['cycle_lengths']):row['ceiling'] for row in previous['excluded_sequences']}
    ceilings = []
    remaining = order - 5
    frontier = [(remaining, required - 5 - 2 * remaining, (5,))]
    while frontier:
        size, lower, cycles = frontier.pop()
        if len(cycles) >= 2 and cycles not in exhausted and cycles.count(5) >= 4:
            ceiling = 0
            for left in range(max(0, size - 20), size // 2 + 1):
                right = size - left
                residual_floor = max(lower, required - CYCLE_BUDGET(cycles) - 2 * size * len(cycles))
                defects = left * right - residual_floor
                if defects >= 0:
                    ceiling = max(ceiling, *terminal_ceilings(left, right, defects, cycles), 0)
            assert ceiling < required, (cycles, ceiling)
            if ceiling:
                ceilings.append(dict(cycle_lengths=cycles, ceiling=ceiling))
        for girth in range(cycles[-1], size + 1, 2):
            rest = size - girth
            if girth != 13 and lower <= girth + 2 * rest + rest ** 2 // 4:
                frontier.append((rest, lower - girth - 2 * rest, cycles + (girth,)))
    assert ceilings
    return dict(order=order, required=required,
                ceiling=max([row['ceiling'] for row in ceilings] + list(exhausted.values())),
                terminal_ceilings=ceilings)


def clique_nine(order):
    exterior = order - 9
    rest = exterior - 12
    ceiling_before_multiple = 44 + exterior + 3 * rest + EDGE_CAP(rest)
    minimum_extra_attachments = BUDGET(order) - ceiling_before_multiple
    assert minimum_extra_attachments >= 28
    return dict(order=order, minimum_extra_attachments=minimum_extra_attachments,
                minimum_multiple_vertices=(minimum_extra_attachments + 6) // 7)


if __name__ == '__main__':
    print(json.dumps(dict(authored_by='EPISTEME', source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          order_43=order_43(), clique_nine=[clique_nine(b) for b in range(38, 50)]),
                     indent=2))

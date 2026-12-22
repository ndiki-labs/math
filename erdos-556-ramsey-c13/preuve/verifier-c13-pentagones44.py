"""Check the remaining cycle-removal budgets for the order-44 block."""

from hashlib import sha256
import json
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
PREVIOUS = run_path(str(ROOT / 'verifier-c13-coupe43-clique9.py'))
BUDGET = PREVIOUS['BUDGET']
CYCLE_BUDGET = PREVIOUS['CYCLE_BUDGET']
TERMINAL_CEILINGS = PREVIOUS['terminal_ceilings']


def verify():
    order = 44
    required = BUDGET(order)
    size = order - 5
    frontier = [(size, required - 5 - 2 * size, (5,))]
    exactly_two = []
    surviving = set()
    while frontier:
        remaining, lower, cycles = frontier.pop()
        if len(cycles) >= 2:
            for left in range(max(0, remaining - 20), remaining // 2 + 1):
                right = remaining - left
                residual_floor = max(lower, required - CYCLE_BUDGET(cycles) - 2 * remaining * len(cycles))
                defects = left * right - residual_floor
                if defects < 0:
                    continue
                ceiling = max(TERMINAL_CEILINGS(left, right, defects, cycles), default=0)
                if ceiling < required:
                    continue
                if len(cycles) == 2:
                    assert (cycles, left, right, ceiling) == ((5, 5), 17, 17, 377)
                    assert CYCLE_BUDGET(cycles) == 20
                    # The actual deficit must vanish at the attained ceiling
                    # when both sides have no vertices below the threshold.
                    assert remaining - defects // ((left - 5) // 2 + 1) >= 6
                    k = (left - 5) // 2
                    for p in range(left + 1):
                        for q in range(right + 1):
                            if not p + q:
                                continue
                            side = right - k - 1
                            missing = max(p * side, q * side, (p + q) * side - p * q)
                            if missing <= defects:
                                cut = remaining + p + q + (left - p == 1) + (right - q == 1)
                                assert left * right - missing + CYCLE_BUDGET(cycles) + 2 * cut < required
                    exactly_two.append(dict(sides=[left, right], ceiling=ceiling,
                                            cut_per_cycle=remaining, residual_defects=0))
                else:
                    assert all(length == 5 for length in cycles)
                    surviving.add(cycles)
        for girth in range(cycles[-1], remaining + 1, 2):
            rest = remaining - girth
            if girth != 13 and lower <= girth + 2 * rest + rest ** 2 // 4:
                frontier.append((rest, lower - girth - 2 * rest, cycles + (girth,)))
    assert len(exactly_two) == 1
    assert sorted(map(len, surviving)) == [3, 4, 5, 6]
    return dict(order=order, budget=required, exactly_two=exactly_two,
                remaining_sequence_lengths=sorted(surviving))


if __name__ == '__main__':
    print(json.dumps(dict(authored_by='EPISTEME',source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          verified=verify()),indent=2))

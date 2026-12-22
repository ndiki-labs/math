"""Check the order-48 cycle-cut budgets without enumerating graphs."""

from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
from runpy import run_path


PRIOR = run_path(str(Path(__file__).with_name('verifier-c13-ordre47-couplage.py')))
ORDER = 48
REQUIRED = PRIOR['PREVIOUS']['PREVIOUS']['PREVIOUS']['BUDGET'](ORDER)
remainder_budget = PRIOR['remainder_budget']
remainder_budget.__globals__['REQUIRED'] = REQUIRED


def prescribed_paths(a, b, defects):
    # Check uniform helper counts, endpoint degrees and an auxiliary crossing.
    threshold_a, threshold_b = (b - 6) // 2, (a - 6) // 2
    helpers_a = a - defects // (threshold_a + 1)
    helpers_b = b - defects // (threshold_b + 1)
    return (min(helpers_a, helpers_b) >= 6
            and b - defects >= max(b // 2 + 1, threshold_a + 3)
            and a - defects >= max(a // 2 + 1, threshold_b + 3)
            and defects < (helpers_a - 2) * helpers_b)


def verify():
    size = ORDER - 5
    assert REQUIRED == 391
    frontier = [(size, REQUIRED - 5 - 2 * size, (5,))]
    ruled_out, open_ceilings = defaultdict(int), defaultdict(int)
    open_counts = defaultdict(int)
    two_pentagons = []
    closed = 0
    while frontier:
        size, floor, cycles = frontier.pop()
        if len(cycles) >= 2:
            for cap, row in remainder_budget(cycles, size, floor):
                if cap < REQUIRED:
                    ruled_out[cycles] = max(ruled_out[cycles], cap)
                elif row is not None and prescribed_paths(*row['sides'], row['defects']):
                    assert cycles == (5, 5)
                    a, b = row['sides']
                    # Two pentagons and their cut contribute at most 20.
                    # If two cycles attach only through the same vertex,
                    # they send at most four edges to the remainder.
                    assert a * b + 20 + 4 < REQUIRED
                    closed += 1
                else:
                    open_ceilings[cycles] = max(open_ceilings[cycles], cap)
                    open_counts[cycles] += 1
                    if row is not None:
                        two_pentagons.append(row)
        for girth in range(cycles[-1], size + 1, 2):
            rest = size - girth
            if girth != 13 and floor <= girth + 2 * rest + rest * rest // 4:
                frontier.append((rest, floor - girth - 2 * rest, cycles + (girth,)))
    excluded = ruled_out.keys() - open_counts.keys()
    assert excluded and open_counts and closed
    return dict(order=ORDER, required=REQUIRED, closed_two_pentagon_budget_rows=closed,
                surviving_two_pentagon_budget_rows=len(two_pentagons),
                surviving_two_pentagon_min_defects=min(row['defects'] for row in two_pentagons),
                excluded_sequences=[dict(cycles=key, ceiling=ruled_out[key])
                                    for key in sorted(excluded)],
                remaining_sequences=[dict(cycles=key, ceiling=open_ceilings[key], rows=open_counts[key])
                                     for key in sorted(open_counts)])


if __name__ == '__main__':
    print(json.dumps(dict(authored_by='EPISTEME', source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          verified=verify()), indent=2))

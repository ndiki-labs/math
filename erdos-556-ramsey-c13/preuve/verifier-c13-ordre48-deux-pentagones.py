"""Check the defect budgets for paths between terminals of the bipartite remainder."""

from hashlib import sha256
import json
from pathlib import Path
from runpy import run_path


PRIOR = run_path(str(Path(__file__).with_name('verifier-c13-ordre48-couplage.py')))
REQUIRED = PRIOR['REQUIRED']
DEFECT_CUTOFF = 30


def verify_paths(a, b, defects):
    # For an endpoint of degree at least three, at least two neighbours have
    # degree at least nine. The column deficits at its neighbours are distinct
    # from the endpoint's row deficits.
    assert defects < 4 * (a - 8)
    assert defects < b - 3 + 2 * (a - 8)
    assert defects < b - 4 + 3 * (a - 8)
    # At most two excluded vertices in each part.
    for nonhelpers in range(defects // 4 + 1):
        assert a - nonhelpers - 2 - 3 >= 4
        assert a - nonhelpers - 2 - min(6, defects - 4 * nonhelpers) >= 4
    for degree in range(max(9, a - defects), a + 1):
        remaining = defects - (a - degree)
        assert degree - remaining // 4 >= 4
        for small_set in (2, 3):
            spent = a - degree + 4 * (degree - small_set - 2)
            assert spent + 2 * small_set > defects


def verify():
    for a, b in ((18, 20), (19, 19), (20, 18)):
        for left, right in ((a, b), (b, a)):
            verify_paths(left, right, DEFECT_CUTOFF)
            residual = DEFECT_CUTOFF - (right - 2)
            assert residual <= 14
            assert min(left - 1, right) - residual >= 3
            verify_paths(left - 1, right, residual)
            verify_paths(right, left - 1, residual)
        # Two vertices of degree at most two, in the same or opposite parts.
        assert min(2 * (a - 2), 2 * (b - 2), a + b - 5) > DEFECT_CUTOFF
        # If there is one such vertex, charge the missing edges to its row.
        edges = a * b - (min(a, b) - 2)
        assert edges + 20 + max(a, b, 4) + 4 < REQUIRED
        assert edges + 11 + max(a, b) + 2 + 4 < REQUIRED
        # If both pentagons attach only to the same vertex of the remainder.
        assert a * b + 20 + 4 < REQUIRED

    # After the two pentagons are removed, charge at most ten edges between
    # them, ten inside them, and four attachments per remaining vertex.
    floor = REQUIRED - 20 - 4 * 38
    closed, remaining = [], []
    for cap, row in PRIOR['remainder_budget']((5, 5), 38, floor):
        if cap < REQUIRED or row is None or PRIOR['prescribed_paths'](*row['sides'], row['defects']):
            continue
        destination = closed if row['defects'] <= DEFECT_CUTOFF else remaining
        destination.append(row)
    assert len(closed) + len(remaining) == PRIOR['verify']()['surviving_two_pentagon_budget_rows']
    return dict(order=48, required=REQUIRED,
                closed_profiles=len(closed), remaining_profiles=len(remaining),
                closed_range=[min(row['defects'] for row in closed), max(row['defects'] for row in closed)],
                remaining_range=[min(row['defects'] for row in remaining), max(row['defects'] for row in remaining)],
                remaining=remaining)


if __name__ == '__main__':
    print(json.dumps(dict(authored_by='EPISTEME', source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          verified=verify()), indent=2))

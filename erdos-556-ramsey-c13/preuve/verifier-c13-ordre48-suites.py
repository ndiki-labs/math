"""Couple the pentagon cuts to fixed path windows in the bipartite remainder."""

from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
import json
from math import comb
from pathlib import Path
from runpy import run_path


PRIOR = run_path(str(Path(__file__).with_name('verifier-c13-ordre48-couplage.py')))
CUTS = PRIOR['PRIOR']
SIDES = CUTS['PREVIOUS']
REQUIRED = PRIOR['REQUIRED']

EXTRA_WINDOWS = (
    ((0, 4, 8), (1, 5, 9), (3, 7, 11), (6, 15), (10, 19),
     (12, 16, 20), (13, 17, 21), (14, 18, 22)),
    ((0, 4, 8), (1, 5, 9), (2, 6, 10), (3, 11), (7, 16), (12, 20),
     (13, 17, 21), (14, 18, 22), (15, 19, 23)),
    ((0, 4, 8), (1, 5, 9), (2, 6, 10), (3, 7, 11), (12, 20),
     (13, 17, 21), (14, 18, 22), (15, 19, 23), (16, 24)),
    ((0, 4, 8), (1, 5, 9), (2, 6, 10), (3, 7, 11), (12, 20), (13, 21),
     (14, 18, 22), (15, 19, 23), (16, 24), (17, 25)),
    ((0, 4, 8), (1, 5, 9), (2, 6, 10), (3, 7, 11), (12, 16, 20), (13, 17, 21),
     (14, 23), (15, 24), (18, 22, 26), (19, 25)),
)


def even_path_ceiling(a, b, c):
    if a <= c:
        return a * b
    if a <= 2 * c:
        return b * c
    return c * (a + b - 2 * c)


def odd_path_ceiling(a, b, c):
    assert c >= 3
    if a <= c or a == b == c + 1:
        return a * b
    if a < 2 * (c + 1):
        return a + (b - 1) * c
    if a == b == 2 * (c + 1):
        return 2 * (c + 1) ** 2
    return (a + b - 2 * c) * c


def path_order(a, b, edges):
    orders = [2 if edges else 0]
    orders.extend(2 * c + 2 for c in range(1, a) if edges > even_path_ceiling(a, b, c))
    orders.extend(2 * c + 3 for c in range(3, a + 1) if edges > odd_path_ceiling(a, b, c))
    if a == 2 and b == 7 and edges >= 13:
        # Three common neighbours of the two vertices give a five-vertex path.
        assert b - (a * b - edges) >= 3
        orders.append(5)
    return max(orders)


def groups(path_length):
    by_four = [tuple(range(i, min(i + 12, path_length), 4))
               for start in range(0, path_length, 12) for i in range(start, min(start + 4, path_length))]
    yield tuple(group for group in by_four if len(group) >= 2)
    yield tuple((i, i + 8) for start in range(0, path_length, 16)
                for i in range(start, min(start + 8, path_length - 8)))
    if path_length >= 18:
        yield ((0, 8), (9, 17), *((i, i + 9) for i in range(1, 8)))
    for window in EXTRA_WINDOWS:
        if max(group[-1] for group in window) < path_length:
            yield window


def window_counts(windows, order):
    positions = [position for interval in windows for position in interval]
    assert len(set(positions)) == len(positions)
    assert all(0 <= position < order for position in positions)
    triples = short_pairs = long_pairs = 0
    for window in windows:
        if len(window) == 3:
            assert window[1] - window[0] == window[2] - window[1] == 4
            triples += 1
        else:
            start, finish = window
            gap = finish - start
            if gap in (4, 6, 7):
                short_pairs += 1
            else:
                assert gap in (8, 9)
                long_pairs += 1
    return triples, short_pairs, long_pairs


@lru_cache(maxsize=None)
def window_gain(pentagons, order):
    counts = tuple(window_counts(window, order) for window in groups(order))
    best = 2 * pentagons * order + 5 * comb(pentagons, 2)
    for support in range(pentagons + 1):
        for neighbours in range(support + 1):
            for common in range(max(0, support + neighbours - pentagons), neighbours + 1):
                unpaired = support - common
                outside = pentagons - support - neighbours + common
                cheap = comb(unpaired, 2) + unpaired * (common + outside) + common * outside
                deficiency = support - neighbours
                gain = max(a * (2 * pentagons - deficiency)
                           + b * (pentagons - deficiency) + c * pentagons
                           for a, b, c in counts)
                best = min(best, 5 * cheap + gain)
    return best


def budgets(cycles, size, floor):
    count = len(cycles)
    pentagons = cycles.count(5)
    outside = CUTS['cycle_budget'](cycles)
    for a in range(max(0, size - 20), size // 2 + 1):
        b = size - a
        base = a * b + outside + 2 * size * count
        max_defects = min(a * b - floor, base - REQUIRED)
        if max_defects < 0:
            continue
        saved = SIDES['same_side_savings'](a, b, max_defects)
        for defects, save in saved.items():
            edges = a * b - defects
            cross = SIDES['cross_cut'](a, b, defects)
            cap = min(base - defects - count * save,
                      edges + outside + sum(cross if g <= 9 else 2 * size for g in cycles))
            if edges > 4 * size:
                cap = min(cap, base - defects - 2 * pentagons)
            pairs = CUTS['disjoint_endpoint_pairs'](size, edges)
            if count == pentagons:
                cap = min(cap, edges + 5 * count + 2 * size * count
                          + CUTS['cuts_less_attachment_loss'](count, pairs))
            if cap >= REQUIRED:
                path = path_order(a, b, edges)
                revised = min(cap, base - defects - window_gain(pentagons, path))
                yield dict(sides=[a, b], defects=defects, edges=edges, path_order=path,
                           prior_ceiling=cap, ceiling=revised)


def verify():
    sequences = {tuple(entry['cycles']): entry['rows'] for entry in PRIOR['verify']()['remaining_sequences']
                 if len(entry['cycles']) >= 3}
    counts = defaultdict(list)
    frontier = [(43, REQUIRED - 5 - 2 * 43, (5,))]
    while frontier:
        size, floor, cycles = frontier.pop()
        if cycles in sequences:
            counts[cycles].extend(budgets(cycles, size, floor))
        for girth in range(cycles[-1], size + 1, 2):
            rest = size - girth
            if girth != 13 and floor <= girth + 2 * rest + rest * rest // 4:
                frontier.append((rest, floor - girth - 2 * rest, cycles + (girth,)))
    assert len(sequences) == 11
    assert {key: len(value) for key, value in counts.items()} == sequences
    closed, open_groups = [], []
    for cycles, rows in sorted(counts.items()):
        ceiling = max(row['ceiling'] for row in rows)
        remaining = [row for row in rows if row['ceiling'] >= REQUIRED]
        if remaining:
            open_groups.append(dict(cycles=cycles, ceiling=ceiling, rows=remaining))
        else:
            closed.append(dict(cycles=cycles, ceiling=ceiling, eliminated=len(rows)))
    assert len(closed) == 9 and len(open_groups) == 2
    return dict(order=48, required=REQUIRED, closed=closed, residual=open_groups,
                closed_ceiling=max(row['ceiling'] for row in closed),
                residual_rows=sum(len(row['rows']) for row in open_groups))


if __name__ == '__main__':
    print(json.dumps(dict(authored_by='EPISTEME', source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          verified=verify()), indent=2))

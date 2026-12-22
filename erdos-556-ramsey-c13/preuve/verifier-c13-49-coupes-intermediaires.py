"""Check weighted path windows for cuts between the two pentagons."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path


PREVIOUS = run_path(str(Path(__file__).with_name('verifier-c13-49-deux-pentagones-ancres.py')))


@lru_cache(maxsize=None)
def attachment_savings(path_order, cut):
    cross = {4, 6, 7}
    if cut >= 5:
        cross.update((5, 8))
    if cut >= 6:
        cross.add(3)
    strong = {7} if cut >= 3 else set()
    if cut >= 5:
        strong.update((4, 6))

    shapes = [((0, distance), 4 if distance in strong else 2)
              for distance in sorted(cross | {8, 9})]
    shapes.extend(((0, left, left + right), 6 if left in strong and right in strong else 4)
                  for left in sorted(cross) for right in sorted(cross) if left + right in (8, 9))
    if cut >= 6:
        shapes.extend(((0, left, right, 9), 5)
                      for left, right in combinations(range(1, 9), 2)
                      if {left, right, right - left, 9 - left, 9 - right} <= cross)
    if cut >= 5:
        shapes.append(((0, 4, 6, 8, 12), 12 if cut == 8 else 10))

    placements = tuple((shape[-1], sum(1 << i for i in shape), savings)
                       for shape, savings in shapes)

    @lru_cache(maxsize=None)
    def pack(position, used):
        if position >= path_order:
            return 0
        saved = pack(position + 1, used >> 1)
        if used & 1:
            return saved
        for end, occupied, gain in placements:
            if position + end < path_order and not used & occupied:
                saved = max(saved, gain + pack(position + 1, (used | occupied) >> 1))
        return saved

    return pack(0, 0)


def verify():
    prior = PREVIOUS['verify']()
    required = prior['required']
    two = {r['defects']: r for r in prior['survivors'] if tuple(r['cycles']) == (5, 5)}
    assert len(two) == 50
    cut_rows = {r['defects']: r for r in prior['budgets']}
    closed, before, after = [], Counter(), Counter()
    kept = []
    for defects, row in two.items():
        left, right = row['sides']
        assert (left, right) == (19, 20)
        path = PREVIOUS['QUATRE']['PREVIOUS']['path_order'](left, right, defects)
        caps = list(cut_rows[defects]['cap_by_cut'])
        for cut in range(2, 9):
            old = min(caps[cut], row['ceiling'])
            window = 4 * (left + right) - attachment_savings(path, cut)
            caps[cut] = min(old, left * right - defects + 10 + cut + window)
            if old >= required:
                before[cut] += 1
                if caps[cut] < required:
                    closed.append(dict(defects=defects, cut=cut, prior_ceiling=old,
                                       ceiling=caps[cut], path_order=path))
                else:
                    after[cut] += 1
        if min(row['ceiling'], max(caps)) >= required:
            kept.append(defects)
    assert sum(after.values()) + len(closed) == sum(before.values())
    excluded_ceiling = max(row['ceiling'] for row in closed)
    assert excluded_ceiling < required
    return dict(authored_by='EPISTEME', order=prior['order'], required=required,
                total_profiles=len(two), remaining_profiles=len(kept), middle_cases_before=dict(before),
                middle_cases_after=dict(after), excluded_pairs=len(closed),
                maximum_excluded=excluded_ceiling,
                exclusions=closed, remaining_profiles_defects=kept)


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))

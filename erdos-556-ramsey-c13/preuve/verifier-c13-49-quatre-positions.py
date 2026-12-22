"""Verify four-position windows on the two-pentagon remainder at order 49."""

from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path


PREVIOUS = run_path(str(Path(__file__).with_name('verifier-c13-49-coupes-et-fenetres.py')))
CUTS = PREVIOUS['C']
INHERITED = PREVIOUS['P']


@lru_cache(maxsize=None)
def window_saving(path, cut):
    cross = {4, 6, 7} if cut >= 2 else set()
    if cut >= 5:
        cross.update((5, 8))
    if cut >= 6:
        cross.add(3)
    if cut >= 9:
        cross.add(2)
    shapes = [((0, distance), 2) for distance in sorted(cross | {8, 9})]
    shapes.extend(((0, left, left+right), 4) for left in sorted(cross) for right in sorted(cross)
                  if left+right in (8, 9))
    if cut >= 6:
        shapes.extend(((0, left, right, 9), 5)
                      for left, right in combinations(range(1, 9), 2)
                      if {left, right, right-left, 9-left, 9-right} <= cross)
    placements = tuple((max(offsets), sum(1 << i for i in offsets), saving)
                       for offsets, saving in shapes)

    @lru_cache(maxsize=None)
    def pack(position, used):
        if position >= path:
            return 0
        best = pack(position+1, used >> 1)
        if used & 1:
            return best
        for end, occupied, saving in placements:
            if position+end < path and not (used & occupied):
                best = max(best, saving+pack(position+1, (used | occupied) >> 1))
        return best

    return pack(0, 0)


def verify():
    prior = PREVIOUS['verify']()
    kept, excluded = [], []
    for row in prior['survivors']:
        if row['cycles'] != [5, 5] and tuple(row['cycles']) != (5, 5):
            kept.append(row)
            continue
        a, b = row['sides']
        defects = row['defects']
        path = PREVIOUS['path_order'](a, b, defects)
        separate = INHERITED['attachment_ceiling']((5, 5), a, b, defects)
        plafonds = []
        for cut in range(11):
            attachments = min(CUTS['two_pentagon_attachments'](a,b,defects,min(cut,2),orientation)
                              for orientation in (False, True))
            windows = 4*(a+b)-window_saving(path,cut)
            plafonds.append(a*b-defects+10+cut+min(separate,attachments,windows))
        ceiling = min(row['ceiling'],max(plafonds))
        if ceiling < prior['required']:
            excluded.append(dict(row,ceiling=ceiling))
        else:
            kept.append(dict(row,ceiling=ceiling))
    assert len(excluded)==27 and len(kept)==155
    assert max(row['ceiling'] for row in excluded)==391
    assert all(row['sides']==[19,20] for row in excluded)
    counts = {n:sum(len(row['cycles'])==n for row in kept) for n in (2,3,4)}
    assert counts=={2:57,3:91,4:7}
    return dict(authored_by='EPISTEME',order=prior['order'],required=prior['required'],
                prior_profiles=prior['remaining_profiles'],excluded=len(excluded),excluded_ceiling=391,
                remaining_profiles=len(kept),remaining_by_pentagons=counts,
                exclusions=excluded,survivors=kept)


if __name__ == '__main__':
    print(json.dumps(verify(),indent=2))

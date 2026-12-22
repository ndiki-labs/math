"""Check the final mixed and tight four-edge cut bounds for the order-49 profiles."""

from collections import Counter
from itertools import combinations
import json
from math import comb
from pathlib import Path
from runpy import run_path


PRIOR = run_path(str(Path(__file__).with_name('verifier-c13-ordre49-triangles-de-coupes.py')))
CUTS = PRIOR['CUTS']
TYPES = ((0,2,3),(1,4),(1,2,3,4))


def exceptional_cut(h):
    bad = 0
    for distance in range(h//2+1):
        possible = (distance,h-distance) if distance else (0,)
        bad_q = sum(weight for weight,lengths in zip((2,1,2),TYPES)
                    if not any(x+y==6 for x in lengths for y in possible))
        bad += (2 if distance else 1)*min(2,bad_q)
    return bad


def mixed_cut_ceiling(cycles):
    others = tuple(g for g in cycles if g!=5)
    count = cycles.count(5)
    limit = {g:CUTS['cycle_budget']((5,g))-5-g for g in set(others)}
    ordinary = sum(limit[g] for g in others)
    mixed = sum(min(2*limit[g],max(2*exceptional_cut(g),limit[g]+2*(g//2)))
                if g in (7,9,11) else 2*limit[g] for g in others)
    six = [0,ordinary]
    seven = [0,ordinary]
    general = [0,ordinary]
    for t in range(2,count+1):
        six.append(max(5*comb(t,2)+t*ordinary,6+10*(t-2)+2*ordinary+six[-2]))
        seven.append(max(six[-1],7+10*(t-2)+mixed+seven[-2]))
        general.append(max(seven[-1],10+9*(t-2)+mixed+general[-2]))
    long_edges = sum(CUTS['cycle_budget'](pair)-sum(pair) for pair in combinations(others,2))
    return sum(cycles)+general[count]+long_edges


def verify():
    first = PRIOR['verify']()
    assert [exceptional_cut(h) for h in (7,9,11)]==[12,12,14]
    kept, excluded = [], []
    remaining = Counter()
    for row in first['survivors']:
        cycles = tuple(row['cycles'])
        a,b = row['sides']
        defects = row['defects']
        ceiling = min(row['ceiling'],a*b-defects+mixed_cut_ceiling(cycles)
                      +PRIOR['attachment_ceiling'](cycles,a,b,defects))
        if ceiling<first['required']:
            excluded.append(ceiling)
        else:
            remaining[cycles] += 1
            kept.append(dict(row,ceiling=ceiling))
    assert (len(excluded),len(kept),max(excluded))==(61,200,391)
    return dict(authored_by='EPISTEME',order=first['order'],required=first['required'],
                original_profiles=first['prior_profiles'],prior_profiles=first['remaining_profiles'],
                excluded=len(excluded),excluded_ceiling=max(excluded),remaining_profiles=len(kept),
                by_sequence=[dict(cycles=g,remaining=n) for g,n in sorted(remaining.items())],
                survivors=kept)


if __name__=='__main__':
    print(json.dumps(verify(),indent=2))

"""Check the shorter cycle cuts and coupled window bounds at order 49."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from math import comb
from pathlib import Path
from runpy import run_path

root=Path(__file__).parent
M=run_path(str(root/'verifier-c13-ordre49-coupes-mixtes.py'))
P=M['PRIOR']
C=M['CUTS']
W=P['WINDOWS']

def pair_cap(a,b):
    if b==9 and a==5:
        return 12
    if b==11 and a==5:
        return 11
    return C['cycle_budget']((a,b))-a-b

@lru_cache(None)
def cuts(cycles):
    others=tuple(g for g in cycles if g!=5)
    count=cycles.count(5)
    ordinary=sum(pair_cap(5,g) for g in others)
    mixed=sum(min(2*pair_cap(5,g),max(2*M['exceptional_cut'](g),pair_cap(5,g)+2*(g//2)))
                if g in (7,9,11) else 2*pair_cap(5,g) for g in others)
    six=[0,ordinary];seven=[0,ordinary];general=[0,ordinary]
    for t in range(2,count+1):
        six.append(max(5*comb(t,2)+t*ordinary,6+10*(t-2)+2*ordinary+six[-2]))
        seven.append(max(six[-1],7+10*(t-2)+mixed+seven[-2]))
        general.append(max(seven[-1],10+9*(t-2)+mixed+general[-2]))
    return sum(cycles)+general[count]+sum(pair_cap(a,b) for a,b in combinations(others,2))

def path_order(a,b,defects):
    if a==2 and b>=3+defects:
        return max(5,W['path_order'](a,b,a*b-defects))
    return W['path_order'](a,b,a*b-defects)

@lru_cache(None)
def gain(t,order):
    counts=[W['window_counts'](window,order) for window in W['groups'](order)]
    ans=2*t*order
    for u in range(t+1):
        for i in range(t-u+1):
            for z in range(t-u-i+1):
                # v = |N_F(B) minus B|, deficiency u - v.
                v=t-u-i-z
                deficit=u-v
                missing=comb(u,2)+u*(i+z)+i*z
                candidate=2*missing+max(x*(2*t-deficit)+y*(t-deficit)+c*t for x,y,c in counts)
                ans=min(ans,candidate)
    return ans


def verify():
    prior = M['verify']()
    groups = Counter()
    excluded, kept = [], []
    for row in prior['survivors']:
        cycles = tuple(row['cycles'])
        a, b = row['sides']
        defects = row['defects']
        pentagons = cycles.count(5)
        path = path_order(a, b, defects)
        inherited = P['attachment_ceiling'](cycles, a, b, defects)
        coupled = 2*(a+b)*len(cycles)-gain(pentagons,path)
        ceiling = min(row['ceiling'],a*b-defects+cuts(cycles)+min(inherited,coupled))
        if ceiling<prior['required']:
            groups[cycles] += 1
            excluded.append(ceiling)
        else:
            kept.append(dict(row,ceiling=ceiling))
    assert (len(excluded),len(kept),max(excluded))==(18,182,391)
    assert all(max(row['cycles'])==5 for row in kept)
    return dict(authored_by='EPISTEME',order=prior['order'],required=prior['required'],
                original_profiles=prior['original_profiles'],prior_profiles=prior['remaining_profiles'],
                excluded=len(excluded),excluded_ceiling=max(excluded),remaining_profiles=len(kept),
                by_sequence=[dict(cycles=g,excluded=n) for g,n in sorted(groups.items())],
                survivors=kept)


if __name__=='__main__':
    print(json.dumps(verify(),indent=2))

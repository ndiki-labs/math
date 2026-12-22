"""Check fixed attachment windows on a path for two pentagons joined by one edge."""

from functools import cache
import json
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
PRIOR = run_path(str(ROOT/'verifier-c13-49-voisinages-disjoints.py'))
PATH_ORDER = PRIOR['PRIOR']['PRIOR']['PRIOR']['PREVIOUS']['QUATRE']['PREVIOUS']['path_order']

# A row is (path positions, upper bound on attachments from the window).
WINDOWS = {
    26: [
        ((0,1,8,9),10), ((2,3,4,10,11,12),13), ((5,6,7,13,14,15),13),
        ((16,18,20,22,24),13), ((17,19,21,23,25),13),
    ],
    27: [
        ((0,1,2,9,10),12), ((3,4,5,11,12,13),13), ((6,7,8,14,15,16),13),
        ((17,19,21,23,25),13), ((18,20,22,24,26),13),
    ],
    29: [
        ((0,1,7,8,9),12), ((2,3,4,10,11,12),13), ((5,6,14),8),
        ((13,21,22),8), ((15,16,17,23,24,25),13), ((18,19,20,26,27,28),13),
    ],
}


def bits(mask):
    while mask:
        i = (mask&-mask).bit_length()-1
        yield i
        mask ^= 1<<i


def kernel():
    adjacency = [0]*10
    edges = [(5*s+i,5*s+(i+1)%5) for s in range(2) for i in range(5)]
    for a,b in [*edges,(0,5)]:
        adjacency[a] |= 1<<b
        adjacency[b] |= 1<<a

    paths = [[0]*11 for _ in adjacency]

    def mark(start,at,used,length):
        paths[start][length] |= 1<<at
        for y in bits(adjacency[at]&~used):
            mark(start,y,used|(1<<y),length+1)

    for a in range(10):
        mark(a,a,1<<a,0)

    signatures = tuple(sorted(
        (mask for mask in range(1<<10) if all(adjacency[a]&mask==0 for a in bits(mask))),
        key=lambda mask:(-mask.bit_count(),mask)))
    assert signatures[0].bit_count()==4
    weights = [mask.bit_count() for mask in signatures]
    return paths,signatures,weights


PATHS,SIGNATURES,WEIGHTS = kernel()
ALL = (1<<len(SIGNATURES))-1
AT_LEAST = [sum(1<<i for i,w in enumerate(WEIGHTS) if w>=d) for d in range(5)]


@cache
def compatible(distance,index):
    if distance>11:
        return ALL
    forbidden = 0
    for anchor in bits(SIGNATURES[index]):
        forbidden |= PATHS[anchor][11-distance]
        if distance==1:
            forbidden |= 1<<anchor
    return sum(1<<i for i,signature in enumerate(SIGNATURES) if not signature&forbidden)


@cache
def certify_window(positions,bound):
    @cache
    def reaches(domains,required):
        if not domains:
            return required<=0
        first,*others = domains
        maximum = sum(WEIGHTS[(mask&-mask).bit_length()-1] for mask in domains)
        if maximum<required:
            return False
        others_maximum = maximum-WEIGHTS[(first&-first).bit_length()-1]
        at = len(positions)-len(domains)
        for i in bits(first&AT_LEAST[max(0,required-others_maximum)]):
            choices = tuple(mask & compatible(positions[j]-positions[at],i)
                            for j,mask in enumerate(others,at+1))
            if all(choices) and reaches(choices,required-WEIGHTS[i]):
                return True
        return False

    assert not reaches((ALL,)*len(positions),bound+1), (positions,bound)
    return reaches.cache_info().currsize


def verify():
    prior = PRIOR['verify']()
    counts = []
    for length,pack in WINDOWS.items():
        cover = sorted(x for positions,_ in pack for x in positions)
        assert cover==list(range(length))
        count = sum(certify_window(tuple(x-positions[0] for x in positions),bound)
                    for positions,bound in pack)
        counts.append(dict(path_order=length,window_states=count,
                           attachment_ceiling=sum(bound for _,bound in pack),
                           window_saving=4*length-sum(bound for _,bound in pack)))
    by_length = {row['path_order']:row for row in counts}
    rows = []
    for profile in prior['residual']:
        defects = profile['defects']
        assert profile['cut']==1
        path = PATH_ORDER(19,20,defects)
        used = by_length[path]
        core_and_remainder = 19*20-defects+11
        attachments = 4*(39-path)+used['attachment_ceiling']
        total = core_and_remainder+attachments
        assert total<prior['required']
        rows.append(dict(defects=defects,path_order=path,attachments=attachments,
                         ceiling=total))
    assert len(rows)==8 and max(row['ceiling'] for row in rows)==390
    return dict(authored_by='EPISTEME',order=49,required=392,excluded_pairs=len(rows),
                max_ceiling=390,remaining_pairs=0,window_certificates=counts,rows=rows)


if __name__=='__main__':
    print(json.dumps(verify(),indent=2))

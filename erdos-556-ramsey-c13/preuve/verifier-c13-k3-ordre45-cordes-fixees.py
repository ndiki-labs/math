"""Vérifier les profils du triangle avec la corde de saut maximal fixée."""

from functools import cache
from itertools import product
from pathlib import Path
from runpy import run_path
import json

ROOT=Path(__file__).parent
RAW=run_path(str(ROOT/'verifier-c13-k3-ordre45-coeur-et-ancres.py'))
PATH=RAW['V']['interval']
FLOOR=RAW['FLOOR']

def path_length(start,end,oriented):
    pairs=tuple(zip((start,*[v for _,v in oriented]),(*[u for u,_ in oriented],end),strict=True))
    used=0
    length=len(oriented)
    for x,y in pairs:
        segment=PATH(x,y)
        if used & segment:
            return None
        used|=segment
        length+=abs(x-y)
    return length

def one_orientations(edge):
    return ((edge,), (edge[::-1],))

@cache
def single_forbidden(p, edge):
    if abs(edge[1]-edge[0])==12:
        return True
    lengths=(path_length(0,p,arcs) for arcs in one_orientations(edge))
    return any(length is not None and 9<=length<p for length in lengths)

@cache
def pair_forbidden(p, edge, other):
    if edge==other:
        return False
    for first,second in ((edge,other),(other,edge)):
        if any(path_length(*second, arcs)==12 for arcs in one_orientations(first)):
            return True
        for ((a,b),),((c,d),) in product(one_orientations(first),one_orientations(second)):
            length=path_length(0,p,((a,b),(c,d)))
            if length is not None and 9<=length<p:
                return True
    return False

@cache
def ceiling(p,a,c):
    if a<0:
        return 0
    fixed=(a,p-c)
    if single_forbidden(p,fixed):
        return None
    options=tuple((i,j) for i in range(p-1) for j in range(i+2,p+1)
                  if i+p-j<=a+c and (i,j)!=fixed
                  and not single_forbidden(p,(i,j)) and not pair_forbidden(p,fixed,(i,j)))
    adj={e:{f for f in options if pair_forbidden(p,e,f)} for e in options}
    # Chaque paire disjointe de cordes incompatibles coûte une arête.
    saving=0
    while any(adj.values()):
        source=min((e for e in adj if adj[e]),key=lambda e:(len(adj[e]),e))
        target=min(adj[source],key=lambda e:(len(adj[e]),e))
        remainder=set(adj)-{source,target}
        adj={e:ad & remainder for e,ad in adj.items() if e in remainder}
        saving+=1
    return min(RAW['V']['chords'](p,9,a+c),1+len(options)-saving)

def offsets(skip):
    return [(-1,-1)] if skip<0 else [(i,skip-i) for i in range(skip+1)]

def verify(candidates):
    closed,residual=[],[]
    branches=0
    for p,marks in candidates:
        size=45-3-p-1
        pending=False
        for skip in range(-1,8):
            for (a,c),(left,right) in product(offsets(skip),product((False,True),repeat=2)):
                chord_cap=ceiling(p,a,c)
                if chord_cap is None:
                    continue
                fixed=3+p+chord_cap+RAW['V']['clique_incidence'](3,p,a,c,left,right)
                previous=RAW['V']['remainder_ceiling'](3,p,a,c,size,marks,left,right)
                if fixed+previous<FLOOR:
                    continue
                branches+=1
                if not RAW['excludes_profile'](3,p,a,c,marks,size-marks,left,right,FLOOR-fixed):
                    pending=True
                    break
            if pending:
                break
        (residual if pending else closed).append([p,marks])
    return dict(authored_by='EPISTEME',order=45,clique=3,before=candidates,closed=closed,residual=residual,branches=branches,floor=FLOOR)
def verify_remaining():
    candidates=[[p,x] for p,counts in ((11,(*range(16),*range(20,26))),(12,range(4)),(13,range(3))) for x in counts]
    result = verify(candidates)
    assert result['closed'] == [[11,15],[12,0],[12,1],[12,2],[12,3],[13,2]]
    assert len(result['residual']) == 23
    return result


if __name__ == '__main__':
    print(json.dumps(verify_remaining(),ensure_ascii=False,indent=2))

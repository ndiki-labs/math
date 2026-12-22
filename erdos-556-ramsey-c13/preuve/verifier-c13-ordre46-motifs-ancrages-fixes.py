"""Vérifier les motifs d’oreilles à ancres fixées pour les petites cliques de C13."""

from functools import cache
from itertools import combinations, product
from math import comb
from pathlib import Path
from runpy import run_path
from sys import argv
import json

ROOT = Path(__file__).parent
BASE = run_path(str(ROOT / "verifier-c13-ordre46-routes-et-ancres.py"))
EAR=BASE["EAR"]
RAW=BASE["RAW"]
route_lengths=BASE["ROUTES"]["route_lengths"]
FLOOR = BASE["FLOOR"]


def ends_for(clique,left_multiple,right_multiple):
    low_sizes = range(2,clique) if left_multiple else (1,)
    high_sizes = range(2,clique) if right_multiple else (1,)
    for a,b in product(low_sizes,high_sizes):
        for same in range(max(0,a+b-clique),min(a,b)+1):
            if a==b==same==1:
                continue
            yield tuple(range(a)),tuple((*range(same),*range(a,a+b-same)))


def forced_bound(clique, size, selected, flags):
    edge,two=flags
    if not selected or edge and two:
        return EAR["rest"](clique,size)
    if not two:
        incident = size if edge else size - selected
    else:
        incident = selected*(size-selected)
    return EAR["rest"](clique,size-selected)+incident


@cache
def candidate_bounds(clique,length,a,c,left,right):
    starts=length+1
    positions=range(starts)
    anchors=range(starts,starts+clique)
    all_vertices=range(starts+clique)
    edges=[(i,i+1) for i in range(length)]
    if a>=0:
        edges.append((a,length-c))
    edges.extend(combinations(anchors,2))
    edges.extend((i,starts+j) for i,labels in ((0,left),(length,right)) for j in labels)
    graph=[set() for _ in all_vertices]
    for i,j in edges:
        graph[i].add(j)
        graph[j].add(i)
    paths=route_lengths(graph)
    if any(paths[i][j]&(1<<12) for i,j in edges):
        return None
    threshold=12-clique
    walks=EAR["paths"](length,a,c)
    endings=(left,right)
    if any(threshold<=d<length for d in walks[0][1]):
        return None
    incidence=len(left)+len(right)
    for i in range(1,length):
        labels=sum(
            not (paths[i][starts+j]&(1<<12))
            and not any(
                threshold<=d<length for side in range(2) for d in walks[i][side]
                if any(k!=j for k in endings[side])
            )
            for j in range(clique)
        )
        incidence+=min(clique-1,labels)

    conflicts=[0]*len(all_vertices)
    for i,j in combinations(all_vertices,2):
        forbidden=bool(paths[i][j]&(1<<11))
        if j<starts:
            forbidden |= threshold<=length-(j-i)+2<length
        elif i<starts:
            forbidden |= any(
                threshold<=d+1<length for side in range(2) for d in walks[i][side]
                if any(starts+key!=j for key in endings[side])
            )
        if forbidden:
            conflicts[i]|=1<<j
            conflicts[j]|=1<<i

    @cache
    def maximum(mask):
        if not mask:
            return 0
        bit=mask&-mask
        i=bit.bit_length()-1
        return max(maximum(mask^bit),1+maximum(mask&~(bit|conflicts[i])))

    def caps(allowed):
        best=-1
        for count in allowed:
            for labels in combinations(anchors,count):
                if any(conflicts[i]&(1<<j) for i,j in combinations(labels,2)):
                    continue
                mask=(1<<starts)-1
                for j in labels:
                    mask&=~conflicts[j]
                best=max(best,count+maximum(mask))
        return best

    def supports(size,counts):
        return tuple(sum(1<<i for i in support) for support in combinations(all_vertices,size)
                     if sum(i>=starts for i in support) in counts
                     and all(not conflicts[i]&(1<<j) for i,j in combinations(support,2)))

    def return_ok(first,second,distance):
        invalid=[sum(1<<j for j in all_vertices if paths[i][j]&(1<<distance)) for i in all_vertices]
        for i in first:
            blocked=0
            while i:
                bit=i&-i
                blocked|=invalid[bit.bit_length()-1]
                i^=bit
            if any(not blocked&j for j in second):
                return True
        return False

    low_counts, high_counts=range(2),range(2,clique)
    low,high=caps(low_counts),caps(high_counts)
    low_support,high_support=supports(low,low_counts),supports(high,high_counts) if high>=0 else ()
    allowed_low=tuple(return_ok(low_support,low_support,d) for d in (10,9))
    allowed_high=tuple(return_ok(high_support,high_support,d) for d in (10,9))
    allowed_union=tuple(
        allowed_low[i] or allowed_high[i] or return_ok(low_support,high_support,d)
        for i,d in enumerate((10,9))
    )
    return incidence,low,high,allowed_low,allowed_high,allowed_union


@cache
def budget(clique,size,marked,low,high,low_paths,high_paths,union_paths):
    if marked and high<0:
        return -1
    unmarked=size-marked
    base=unmarked*(low-1)+marked*(high-1)
    return max(
        base+i+j+min(EAR["rest"](clique,size),
            forced_bound(clique,size,i,low_paths),
            forced_bound(clique,size,j,high_paths),
            forced_bound(clique,size,i+j,union_paths))
        for i,j in product(range(unmarked+1),range(marked+1))
    )


def try_profile(clique,length,marked):
    size=45-clique-length
    threshold=12-clique
    old=RAW["PREVIOUS"]["excludes_profile"] if clique!=3 else RAW["excludes_profile"]
    worst=0
    for skip in range(-1,11-clique):
        for (a,c),flags in product(BASE["CHORDS"]["offsets"](skip),product((False,True),repeat=2)):
            chords=BASE["CHORDS"]["ceiling"](length,a,c) if clique==3 else EAR["chords"](length,threshold,skip)
            if chords is None:
                continue
            fixed=comb(clique,2)+length+chords+EAR["clique_incidence"](clique,length,a,c,*flags)
            coarse=fixed+EAR["remainder_ceiling"](clique,length,a,c,size,marked,*flags)
            if coarse<FLOOR or old(clique,length,a,c,marked,size-marked,*flags,FLOOR-fixed):
                continue
            for left,right in ends_for(clique,*flags):
                limits=candidate_bounds(clique,length,a,c,left,right)
                if limits is None:
                    continue
                incidence,*supports=limits
                if supports[1]<0 and marked:
                    continue
                new_fixed=min(fixed,comb(clique,2)+length+chords+incidence)
                ceiling=new_fixed+budget(clique,size,marked,*supports)
                if ceiling>=FLOOR and not old(clique,length,a,c,marked,size-marked,*flags,FLOOR-new_fixed):
                    return None
                worst=max(worst,min(ceiling,FLOOR-1))
    return worst


def verify(previous):
    assert previous["order"] == BASE["ORDER"] and previous["floor"] == FLOOR
    rows = []
    for family in previous["results"]:
        clique = family["clique"]
        excluded, residual = [], []
        for profile in family["residual"]:
            upper = try_profile(clique, profile["length"], profile["marked"])
            if upper is None:
                residual.append(profile)
            else:
                assert upper < FLOOR
                excluded.append(dict(length=profile["length"], marked=profile["marked"], ceiling=upper))
        rows.append(dict(clique=clique, excluded=excluded, residual=residual))
    assert [(len(row["excluded"]), len(row["residual"])) for row in rows] == [(5, 39), (21, 12), (13, 11)]
    return dict(authored_by="EPISTEME", order=BASE["ORDER"], floor=FLOOR, results=rows)


if __name__ == "__main__":
    previous = json.loads(Path(argv[1]).read_bytes()) if len(argv) > 1 else BASE["verify"]()
    print(json.dumps(verify(previous), ensure_ascii=False, indent=2))

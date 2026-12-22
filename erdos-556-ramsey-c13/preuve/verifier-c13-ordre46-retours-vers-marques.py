"""Rejouer les retours vers les marques pour le triangle de C13 à l’ordre 46."""

from functools import cache
from itertools import combinations, product
from pathlib import Path
from runpy import run_path
import json
from sys import argv

ROOT = Path(__file__).parent
MOTIF=run_path(str(ROOT/"verifier-c13-ordre46-motifs-ancrages-fixes.py"))
BASE, RAW, EAR = (MOTIF[key] for key in ("BASE", "RAW", "EAR"))
ROUTES = BASE["ROUTES"]
FLOOR = BASE["FLOOR"]


@cache
def remote(p,a,c,left,right):
    anchors=tuple(range(p+1,p+4))
    graph=[set() for _ in range(p+4)]
    edges=[(i,i+1) for i in range(p)]+list(combinations(anchors,2))
    edges.extend((i,p+1+key) for i, keys in ((0,left),(p,right)) for key in keys)
    if a>=0:
        edges.append((a,p-c))
    for i,j in edges:
        graph[i].add(j)
        graph[j].add(i)
    paths=ROUTES["route_lengths"](graph)
    blocked=[set() for _ in graph]
    for i,j in combinations(range(p+4),2):
        forbidden = bool(paths[i][j]&(1<<11))
        if j<=p:
            forbidden |= 9 <= p-(j-i)+2 < p
        elif i<=p:
            forbidden |= any(9<=d+1<p for vals,ends in zip(EAR["paths"](p,a,c)[i],(left,right),strict=True)
                            for d in vals if any(p+1+x!=j for x in ends))
        if forbidden:
            blocked[i].add(j)
            blocked[j].add(i)

    def max_incidence(length,counts):
        best=0
        for witnesses in combinations(anchors,2):
            free=[i for i in range(p+4) if not any(paths[i][j]&(1<<(11-length)) for j in witnesses)]
            for count in range(len(free), best, -1):
                if any(sum(i>p for i in support) in counts
                       and all(j not in blocked[i] for i,j in combinations(support,2))
                       for support in combinations(free,count)):
                    best=count
                    break
        return best
    return tuple(max(2,max_incidence(length,(2,))) for length in range(1,9)),max_incidence(1,(0,1))


@cache
def budget(n,m,limits,remote_limits,floor):
    l=n-m
    low,high,path_low,path_high,path_union=limits
    max_remote, low_remote=remote_limits
    e_cap=min(EAR["rest"](3,n),max(n*n//4,EAR["short_circumference"](3,n)))
    base=l*low+m*high
    counts=[[] for _ in range(e_cap+1)]
    # For a fixed total of internal edges, count the maximum number of saturated supports.
    for i,j in product(range(l+1),range(m+1)):
        maximum=min(e_cap,ROUTES["induced_edge_cap"](n,i,path_low),
                    ROUTES["induced_edge_cap"](n,j,path_high),
                    ROUTES["induced_edge_cap"](n,i+j,path_union))
        counts[maximum].append(i+j)
    credit=[0]*(e_cap+1)
    for e in range(e_cap,-1,-1):
        credit[e]=max(max(counts[e],default=0),credit[e+1] if e<e_cap else 0)
    if not m:
        return max(e + base - (n-credit[e]) for e in range(e_cap+1))
    ceiling=0
    for a,b,e_mark,e_light,e_cross in RAW["core_budgets"](3,m,l):
        if not a and min(m,l)>=4:
            e_cross=min(e_cross,4*(n-4))
        e_light=min(e_light,max(l*l//4,EAR["short_circumference"](3,l)))
        for marked_edges in range(e_mark+1):
            for crossing in range(5*b, min(e_cross,e_cap-marked_edges)+1):
                if marked_edges>RAW["marked_column_cap"](m,l,9,m*l-crossing):
                    continue
                upper=min(e_light,e_cap-marked_edges-crossing)
                if marked_edges+crossing+upper+base<floor:
                    continue
                endpoints=RAW["endpoint_counts"](m,l,marked_edges,crossing,9)
                saving=min(l,(crossing+m-1)//m)*(low-low_remote)
                saving+=max(count*max(0,high-max_remote[length-1]) for length,count in endpoints)
                for light_edges in range(upper+1):
                    e=marked_edges+crossing+light_edges
                    ceiling=max(ceiling,e+base-max(saving,n-credit[e]))
                    if ceiling>=floor:
                        return ceiling
    return ceiling


def profile(p,m):
    n=42-p
    ceiling=0
    for skip in range(-1,8):
        for (a,c),flags in product(BASE["CHORDS"]["offsets"](skip),product((False,True),repeat=2)):
            chords=BASE["CHORDS"]["ceiling"](p,a,c)
            if chords is None:
                continue
            fixed=3+p+chords+EAR["clique_incidence"](3,p,a,c,*flags)
            if fixed+EAR["remainder_ceiling"](3,p,a,c,n,m,*flags)<FLOOR:
                continue
            for left,right in MOTIF["ends_for"](3,*flags):
                result=MOTIF["candidate_bounds"](3,p,a,c,left,right)
                if result is None:
                    continue
                s,*caps=result
                new_fixed=min(fixed,3+p+chords+s)
                cap=budget(n,m,tuple(caps),remote(p,a,c,left,right),386-new_fixed)
                ceiling=max(ceiling,new_fixed+cap)
                if ceiling>=386:
                    return None
    return ceiling


def verify(previous):
    assert previous["order"] == BASE["ORDER"] and previous["floor"] == FLOOR
    triangle, fourth, fifth = previous["results"]
    assert triangle["clique"] == 3 and not fourth["residual"] and not fifth["residual"]
    excluded, residual = [], []
    for row in triangle["residual"]:
        if profile(row["length"], row["marked"]) is not None:
            excluded.append(dict(length=row["length"], marked=row["marked"], ceiling=FLOOR - 1))
        else:
            residual.append(row)
    assert [(row["length"], row["marked"]) for row in excluded] == [
        (11, 25), (11, 26), (11, 27), (12, 18), (12, 19), (12, 20),
    ]
    assert len(residual) == 33
    return dict(authored_by="EPISTEME", order=BASE["ORDER"], floor=FLOOR, clique=3,
                excluded=excluded, residual=residual)


if __name__ == "__main__":
    print(json.dumps(verify(json.loads(Path(argv[1]).read_bytes())), ensure_ascii=False, indent=2))

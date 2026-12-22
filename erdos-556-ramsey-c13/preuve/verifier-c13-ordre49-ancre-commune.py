"""Coupler le nettoyage biparti, les ancres et l’indépendance à l’ordre 49."""

from functools import cache
import json
from itertools import combinations
from pathlib import Path
from runpy import run_path
from sys import argv

ROOT = Path(__file__).parent
JOINT = run_path(str(ROOT / "verifier-c13-ordre49-cordes-jointes.py"))
ENGINE, PRIOR = JOINT["ENGINE"], JOINT["PRIOR"]
BASE, BASE_REST = JOINT["BASE"], PRIOR["remainder_budget"]
catalog = PRIOR["support_catalog"]
maximum_pair = PRIOR["SHARED"]["maximum_pair"]
general_clean = PRIOR["bound_cleaned_sides"]
central_cut = ()
active_cut = ()


@cache
def alpha_mask(adj, mask):
    if not mask:
        return 0
    bit = mask & -mask
    rest = mask ^ bit
    return max(alpha_mask(adj, rest),
               1 + alpha_mask(adj, rest & ~adj[bit.bit_length()-1]))


def upper_sum_pair(left,right,index):
    if not left or not right:
        return -1
    return maximum_pair(left,right,index)


def capacities(left, right, support, adj):
    left = tuple(left)
    right = tuple(right)
    while left and right:
        new_left = tuple(row for row in left if any(not row[2] & r[1] for r in left)
                         and any(not row[3] & r[1] for r in right))
        new_right = tuple(row for row in right if any(not row[2] & r[1] for r in right)
                          and any(not row[3] & r[1] for r in left))
        if (new_left,new_right) == (left,right):
            break
        left,right = new_left,new_right
    if not left or not right:
        return None
    whole = (1 << len(adj)) - 1
    uncovered_left = whole & ~support
    uncovered_right = whole
    for _,mask,*_ in left:
        uncovered_left &= ~mask
    for _,mask,*_ in right:
        uncovered_right &= ~mask
    return (left[0][0], right[0][0], upper_sum_pair(left,left,2), upper_sum_pair(right,right,2),
            upper_sum_pair(left,right,3), alpha_mask(adj,uncovered_left), alpha_mask(adj,uncovered_right),
            any(a[0]==b[0]==3 and not a[2] & b[1] for a in left for b in left),
            any(a[0]==b[0]==3 and not a[2] & b[1] for a in right for b in right))


@cache
def cut_capacities(length,a,c,left,right,extra,contact,marks):
    plain,marked = catalog(length,a,c,left,right,extra,contact)
    _,graph,paths = ENGINE["motif_paths"](length,a,c,left,right,extra,contact)
    upper = [set(neighbours) for neighbours in graph]
    for i,j in combinations(range(len(graph)),2):
        if paths[i][j] & (1<<12):
            continue
        if j <= length:
            if a < 0 or 9 <= length-(j-i)+1 < length:
                continue
            if i + length - j > a+c:
                continue
        elif i <= length:
            if i in (0,length):
                continue
            if ENGINE["ear_incidence"](length,a,c,left,right,extra,((i,j),)) < 0:
                continue
        else:
            continue
        upper[i].add(j)
        upper[j].add(i)
    adj = tuple(sum(1<<v for v in neighbours) for neighbours in upper)
    anchor = ((1 << 3)-1) << (length+1)
    none = set()
    for i in range(3):
        forbidden=anchor ^ (1 << (length+1+i))
        valid=[row for row in plain if not row[1]&forbidden]
        result = capacities(valid,valid,0,adj)
        if result is not None:
            none.add(result)
    with_mark = set()
    if marks:
        plain_no_anchor=[row for row in plain if not row[1]&anchor]
        for weight,support,same,cross in marked:
            near=[row for row in plain_no_anchor if not row[1]&same]
            far=[row for row in plain_no_anchor if not row[1]&cross]
            result=capacities(near,far,support,adj)
            if result is not None:
                with_mark.add((weight,*result))
    return tuple(sorted(none)),tuple(sorted(with_mark))


def pair_caps(length,a,c,left,right,extra=None,contact=None):
    result=PRIOR["pair_caps"](length,a,c,left,right,extra,contact)
    if result is None:
        return None
    caps, remotes = result
    refined = cut_capacities(length,a,c,left,right,extra,contact,ENGINE["CURRENT_MARKS"])
    return caps, (*remotes[:-1], refined, remotes[-1])


@cache
def refined_cut(n, marks, low, high, a, b, structures):
    no_mark, with_mark = structures
    best = -1
    lights = n - marks

    def bound(x,y,params,mark_in_a):
        p,q,ev_a,ev_b,odd,alpha_a,alpha_b,triple_a,triple_b = params
        if x+mark_in_a+alpha_a>20 or y+alpha_b>20:
            return -1
        total_a=min(x*p,x*ev_a//2,x*low)
        total_b=min(y*q,y*ev_b//2,y*low)
        if not triple_a and ev_a<=6:
            total_a=min(total_a,2*x+2)
        if not triple_b and ev_b<=6:
            total_b=min(total_b,2*y+2)
        cross = (y * odd + (x-y)*total_a//x if x>=y
                 else x * odd + (y-x)*total_b//y)
        return min(total_a+total_b,cross)

    if a+b<=lights:
        outside=(lights-a-b)*low + marks*high
        for params in no_mark:
            total=bound(a,b,params,0)
            if total>=0:
                best=max(best,total+outside)
    if marks and a+b-1<=lights:
        outside=(lights-a-b+1)*low
        for weight,*params in with_mark:
            for x,y in ((a-1,b),(b-1,a)):
                total=bound(x,y,params,1)
                if total>=0:
                    best=max(best,total+min(weight,high)+outside)
    return best


def clean_bound(n,marks,low,high,a,b,even,odd):
    old=general_clean(n,marks,low,high,a,b,even,odd)
    return min(old,refined_cut(n,marks,low,high,a,b,active_cut)) if active_cut else old


@cache
def clean_sizes(a, b, defects):
    if min(a,b) < 6:
        return ()
    # Six auxiliaires à faible défaut sur chaque côté. Les extrémités
    # des chemins peuvent avoir un défaut plus grand que les auxiliaires.
    aux_a = defects // (a - 5)
    aux_b = defects // (b - 5)
    aux_count_a = a - defects // (aux_a + 1)
    aux_count_b = b - defects // (aux_b + 1)
    valid = set()
    for da in range(aux_a, defects + 1):
        x = a - defects // (da + 1)
        even_a = b - min(2 * da, defects)
        long_a = b - min(da + aux_a, defects)
        if x < 6 or even_a < 1 or long_a < 5:
            continue
        for db in range(aux_b, defects + 1):
            y = b - defects // (db + 1)
            even_b = a - min(2 * db, defects)
            long_b = a - min(db + aux_b, defects)
            if y < 6 or even_b < 1 or long_b < 5:
                continue
            if (long_a >= 6 and aux_count_a - db >= 2
                    or long_b >= 6 and aux_count_b - da >= 2):
                valid.add((x,y))
    return tuple((x,y) for x,y in valid if not any(x<=u and y<=v and (x,y)!=(u,v) for u,v in valid))


@cache
def strengthened(n, edges, marks, low, high, even, odd, cut):
    globals_to_restore = PRIOR["bound_cleaned_sides"].__globals__
    previous = globals_to_restore["active_cut"]
    globals_to_restore["active_cut"] = cut
    try:
        stops=ENGINE["bipartite_stops"](n,edges)
        if not stops:
            return (n-marks)*low+marks*high
        ceilings=[]
        for size, needed in stops:
            for a in range(1,size//2+1):
                b=size-a
                defects=a*b-needed
                if defects<0 or b>20:
                    continue
                opts=clean_sizes(a,b,defects)
                if not opts:
                    return (n-marks)*low+marks*high
                ceilings.append(min(clean_bound(n,marks,low,high,x,y,even,odd) for x,y in opts))
        return max(ceilings, default=-1)
    finally:
        globals_to_restore["active_cut"] = previous

@cache
def core_bound(n,edges,marks,low,high,even,odd,cut,flags):
    global active_cut
    active_cut=flags
    try:
        return strengthened.__wrapped__(n,edges,marks,low,high,even,odd,cut)
    finally:
        active_cut=()


def common_neighbours(n,edges,marks,low,high,even,odd):
    cut=BASE_REST.__wrapped__.__globals__["current_cut"]
    return core_bound(n,edges,marks,low,high,even,odd,cut,central_cut)


@cache
def remainder(n,marks,low,high,restrictions,credits):
    global central_cut
    caps, data=restrictions
    central_cut=data[-2]
    try:
        return BASE_REST.__wrapped__(n,marks,low,high,(caps,(*data[:-2],data[-1])),credits)
    finally:
        central_cut=()


def verify(mark,depth=8):
    ENGINE.update(pair_caps=pair_caps,bound_cleaned_sides=clean_bound,cap_from_common_neighbours=common_neighbours,
                  remainder_budget=remainder,COMMON_NEIGHBOURS=True,CHECK_SQUARE=True,CURRENT_MARKS=mark)
    JOINT["couple_chords"].__globals__["pair_caps"] = pair_caps
    profile=BASE["configure"](3)
    JOINT["couple_chords"](profile)
    return profile(49,11,mark,392,depth=depth,mark_credits=True)


def replay(marks_to_replay=()):
    data = json.loads((ROOT / "certificat-c13-ordre49-triangle-cordes-jointes.json").read_bytes())
    excluded, residual = [], []
    for row in data["residual"]:
        mark = row["marked"]
        if marks_to_replay and mark not in marks_to_replay:
            continue
        assert row["length"] == 11
        remainder.cache_clear()
        ENGINE["anchored_cap"].cache_clear()
        ceiling = verify(mark)
        if ceiling is None:
            residual.append(row)
        else:
            assert ceiling < 392
            excluded.append(dict(**row, ceiling=ceiling))
    return dict(authored_by="EPISTEME", order=49, clique=3, floor=392,
                excluded=excluded, residual=residual)

if __name__ == "__main__":
    print(json.dumps(replay(tuple(map(int, argv[1:]))), ensure_ascii=False, indent=2))

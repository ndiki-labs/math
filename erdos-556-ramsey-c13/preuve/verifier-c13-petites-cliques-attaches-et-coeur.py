"""Check the joint ear, clique, and remainder bounds for clique orders three to five."""

from functools import cache
import json
from math import comb
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
PREVIOUS = run_path(str(ROOT / 'verifier-c13-clique6.py'))
REST = PREVIOUS['EDGE_CAP']
path_cap = PREVIOUS['path_cap']


@cache
def rest(clique,n):
    q,r=divmod(n,clique)
    return min(REST(n), comb(n,2)-clique*comb(q,2)-r*q)

def interval(left,right):
    return ((1<<(abs(right-left)+1))-1)<<min(left,right)

@cache
def paths(p,a,c):
    result=[]
    chord=(a,p-c) if a>=0 else None
    for i in range(p+1):
        ends=[]
        for endpoint in (0,p):
            values=[abs(endpoint-i)]
            if chord:
                for start,finish in (chord,chord[::-1]):
                    if not interval(endpoint,start)&interval(finish,i):
                        values.append(abs(endpoint-start)+1+abs(finish-i))
            ends.append(values)
        result.append(ends)
    return result

@cache
def attach(p,threshold,a,c,returns,single_restriction=()):
    permitted=[i for i,ends in enumerate(paths(p,a,c))
               if all(not threshold<=d+1+q<p for row in ends for d in row for q in returns)
               and all(not threshold <= d+1<p for j in single_restriction for d in ends[j])]
    spacing=p+3-threshold
    best=[0]*(p+2)
    for i in range(p,-1,-1):
        best[i]=best[i+1]
        if i in permitted:
            best[i]=max(best[i],max(sum(i<=v<=j for v in permitted)+best[min(p+1,j+spacing)]
                      for j in permitted if i<=j<=i+2))
    return best[0]

def clique_incidence(clique,p,a,c,left_multiple,right_multiple):
    threshold=12-clique
    current=2+(clique-2)*(left_multiple+right_multiple)
    if p==11:
        current=min(current,clique)
    for left,right in paths(p,a,c)[1:p]:
        left_restricted=any(threshold<=d<p for d in left)
        right_restricted=any(threshold<=d<p for d in right)
        if (left_restricted and right_restricted or left_restricted and left_multiple
             or right_restricted and right_multiple):
            continue
        current+=1 if left_restricted or right_restricted else clique-1
    return current

@cache
def plain_incidence(p,threshold,a,c,returns,left_multiple,right_multiple):
    restrictions=[(0,1)]
    if not left_multiple:
        restrictions.append((1,))
    if not right_multiple:
        restrictions.append((0,))
    return max(attach(p,threshold,a,c,returns),
               1+max(attach(p,threshold,a,c,returns,restrict) for restrict in restrictions))

def chords(p,threshold,t):
    if t<0:return 0
    remaining={(i,j) for i in range(t+1) for j in range(t-i+1)}
    saved=0
    for a,c in sorted(remaining):
        if (a,c) not in remaining:continue
        peers=[(b,d) for b,d in sorted(remaining) if a<b and c>d and 3<=b-a+c-d<=p+2-threshold]
        if peers:
            remaining.remove((a,c))
            remaining.remove(peers[0])
            saved+=1
    return comb(t+2,2)-saved

@cache
def short_circumference(clique,size):
    ceiling=0
    for block in range(2,size+1):
        q,r=divmod(block,clique)
        turan=comb(block,2)-clique*comb(q,2)-r*q
        block_max=max(55+2*(block-11),21+6*(block-7)) if block>=13 else comb(block,2)
        ceiling=max(ceiling,min(turan,block_max)+short_circumference(clique,size-block+1))
    return ceiling

@cache
def good_options(clique,n,edges):
    choices=[]
    for size in range(n,11,-1):
        if edges<=short_circumference(clique,size):
            return ()
        if edges>size*size//4:
            break
        splits=[]
        for small in range(size//2+1):
            large=size-small
            defects=small*large-edges
            if defects<0:
                continue
            options=[]
            for part in range(6,small+1):
                cap=(part-2)//2
                per_side=defects//(cap+1)
                if small-per_side>=part:
                    options.append((size-2*defects//(cap+1),large,small-per_side))
            if not options:
                return ()
            splits.append(tuple(options))
        if splits:
            choices.extend(splits)
        if edges>(size-1)**2//4+1:
            break
        edges-=(size+1)//3
    else:
        return ()
    return tuple(choices)

@cache
def dense_coupled(clique,n,h,cap,marked_incidence,plain_incidence_with_anchor):
    best=0
    basic=h*marked_incidence+(n-h)*plain_incidence_with_anchor
    max_k=clique-1
    for edges in range(cap+1):
        choices=good_options(clique,n,edges)
        limit=basic
        if choices:
            worst=max(min(
                min(3*good+6,6*good) + max(max_k,large) +
                max(k*marked_incidence+(n-good-k)*plain_incidence_with_anchor
                    for k in range(max(0,h-good),min(h,n-good)+1))
                for good,large,small in options) for options in choices)
            limit=min(limit,worst)
        best=max(best,edges+limit)
    return best

@cache
def remainder_ceiling(clique,p,a,c,n,marked,left_multiple,right_multiple):
    threshold=12-clique
    degree=(threshold+1)//2
    plain=n-marked
    m_base=(clique-1)+attach(p,threshold,a,c,(0,))
    l_base=plain_incidence(p,threshold,a,c,(),left_multiple,right_multiple)
    m_core=(clique-1)+attach(p,threshold,a,c,tuple(range(0,2*degree,2)))
    l_core=plain_incidence(p,threshold,a,c,tuple(range(1,2*degree,2)),left_multiple,right_multiple)
    eM=path_cap(marked,threshold)
    eL=rest(clique,plain)
    eQ=rest(clique,n)
    cut=min(marked*plain,(degree-1)*n)
    result=min(m_base*marked+l_base*plain+min(eQ,cut+eM+eL),
               dense_coupled(clique,n,marked,min(eQ,cut+eM+eL),m_base,l_base))
    for components in range(1,min(marked,plain)//degree+1):
        core_marks=degree*components
        cap_mark=eM
        if threshold%2:
            cap_mark=min(cap_mark,components*comb(degree,2)+path_cap(marked-core_marks,threshold))
        for core_plain in range(core_marks,plain+1):
            cap_cut=min(marked*plain,(degree-1)*n+core_plain-(degree-1)*core_marks)
            minimum_large=(core_plain+components-1)//components
            maximum_large=core_plain-degree*(components-1)
            cap_plain=min(eL,max(
                (comb(size,2) if size==degree else size//2)+(plain-size)+rest(clique,plain-size)
                for size in range(minimum_large,maximum_large+1)))
            limit=min(eQ,cap_cut+cap_mark+cap_plain)
            incidence=(m_base*(marked-core_marks)+m_core*core_marks+
                       l_base*(plain-core_plain)+l_core*core_plain)
            result=max(result,min(limit+incidence,
                          dense_coupled(clique,n,marked,limit,m_base,l_base)))
    return result

@cache
def ear_ceiling(b,clique,p):
    threshold=12-clique
    n=b-clique-p-1
    best=0
    profiles=[]
    floor=392-comb(50-b,2)
    for marked in range(n+1):
        result=0
        for t in range(-1,11-clique):
            for a,c in ([(-1,-1)] if t<0 else [(a,t-a) for a in range(t+1)]):
                for left_multiple,right_multiple in ((False,False),(False,True),(True,False),(True,True)):
                    base=comb(clique,2)+clique_incidence(clique,p,a,c,left_multiple,right_multiple)+p+chords(p,threshold,t)
                    result=max(result,base+remainder_ceiling(clique,p,a,c,n,marked,left_multiple,right_multiple))
        best=max(best,result)
        if result>=floor:profiles.append((marked,result))
    return best,profiles


def check_clique(clique):
    orders = []
    for order in range(38, 50):
        floor = 392 - comb(50 - order, 2)
        ceilings = [ear_ceiling(order, clique, length)
                    for length in range(11, order - clique)]
        profiles = [
            dict(length=length, multiple=multiple, ceiling=cap)
            for length, (_, candidates) in enumerate(ceilings, 11)
            for multiple, cap in candidates
        ]
        orders.append(dict(order=order, floor=floor,
                           ceiling=max(cap for cap, _ in ceilings), profiles=profiles))
    assert [row['order'] for row in orders if not row['profiles']] == [38, 39, 40, 41]
    return dict(clique=clique, orders=orders)


if __name__ == '__main__':
    print(json.dumps(dict(authored_by='EPISTEME', cliques=[check_clique(clique) for clique in (3, 4, 5)]), indent=2))

"""Independent exact checks for the bounded initial C13 reductions.

The graph implications are written in INITIAL-REDUCTIONS.md. This program
checks their integer budgets and the supplied finite cycle witnesses.
"""
from fractions import Fraction
from itertools import combinations,permutations
from math import comb
from pathlib import Path
import json,sys

ROOT=Path(__file__).resolve().parents[1]

def extremal(n):
    if n<13:return comb(n,2)
    if n<22:return 66+comb(n-11,2)
    return n*n//4

def kopylov(n,k):
    return max(comb(k-a,2)+a*(n-k+a) for a in (2,(k-1)//2))

def cap(n):
    if n<13:return comb(n,2)
    return min(extremal(n),max(n*n//4,(n-1)**2//4+1,kopylov(n,13)))

def partition_budget(cost,maximum,omit=()):
    """Enumerate integer partitions of used cost, rather than a DP recurrence."""
    best=-1;profiles=[];visited=0
    def visit(remaining,largest,value,parts):
        nonlocal best,profiles,visited
        visited+=1
        if value>best:best=value;profiles=[parts]
        elif value==best and len(profiles)<8:profiles.append(parts)
        for amount in range(min(remaining,largest),0,-1):
            if amount+1 not in omit:
                visit(remaining-amount,amount,value+cap(amount+1),parts+(amount+1,))
    visit(cost,maximum-1,0,())
    return dict(cap=best,profiles=profiles,partitions_visited=visited)

def cycle_edges(vertices,n,length):
    assert len(vertices)==length and len(set(vertices))==length
    assert all(0<=x<n for x in vertices)
    return {tuple(sorted((u,v))) for u,v in zip(vertices,vertices[1:]+vertices[:1])}

def chord_checks():
    data=json.loads((ROOT/'preuve/c13-bloc36-temoins-cordes.json').read_text())
    long_cases=0
    for row in data['long_cycles']:
        n=row['order'];assert 15<=n<=19
        e=cycle_edges(row['opposite_cycle'],n,13)
        assert all(min(v-u,n-v+u) in (n-13,n-12) for u,v in e)
        rotations=[cycle_edges([(x+s)%n for x in row['opposite_cycle']],n,13) for s in range(n)]
        for hole in combinations(range(n),2):
            assert any(hole not in r for r in rotations)
            long_cases+=1
    assert len(data['long_cycles'])==5
    base=cycle_edges(list(range(14)),14,14)
    parity_cases=0;special=0
    for row in data['parity_chords']:
        assert row['chord'] in (4,6)
        assumed=base|{(0,row['chord'])}
        opposite=set()
        for step in row['opposite_steps']:
            edge=tuple(sorted(step['edge']))
            tested=cycle_edges(step['cycle'],14,13)
            assert edge not in assumed|opposite and edge in tested and tested-{edge}<=assumed
            opposite.add(edge)
        candidates=[cycle_edges(c,14,13) for c in row['opposite_cycles']]
        assert all(c<=opposite for c in candidates)
        exceptional={tuple(sorted(t['hole'])):t for t in row['exceptional_holes']}
        for hole in [None]+[e for e in combinations(range(14),2) if e not in assumed]:
            if any(hole not in c for c in candidates):
                assert any(c<=opposite-{hole} for c in candidates)
            else:
                trace=exceptional[hole];known=[set(assumed),set()]
                for step in trace['steps']:
                    edge=tuple(sorted(step['edge']));colour=step['colour']
                    assert colour in (0,1) and edge!=hole and edge not in known[0]|known[1]
                    tested=cycle_edges(step['forbidden_cycle'],14,13)
                    assert edge in tested and tested-{edge}<=known[1-colour]
                    known[colour].add(edge)
                assert cycle_edges(trace['cycle'],14,13)<=known[trace['colour']]
                special+=1
            parity_cases+=1
    assert len(data['parity_chords'])==2 and special==13
    assert cycle_edges([0]+list(range(2,14)),14,13)<=base|{(0,2)}
    return dict(long_cycle_hole_cases=long_cases,parity_chord_hole_cases=parity_cases,exceptional_chains=special,skip_two_chord_checked=True)

def prescribed_path_checks():
    cases=0
    for hole in combinations(range(5),2):
        for s in range(5):
            for t in range(5):
                if s==t:continue
                internal=[x for x in range(5) if x not in (s,t)]
                assert any(all(tuple(sorted(e))!=hole for e in zip((s,)+mid+ (t,),((s,)+mid+(t,))[1:])) for mid in permutations(internal))
                cases+=1
    # Four vertices would not suffice for this statement with prescribed ends.
    assert not any(all(tuple(sorted(e))!=(2,3) for e in zip((0,)+mid+(1,),((0,)+mid+(1,))[1:])) for mid in permutations((2,3)))
    degree_rows=[];degree_cases=0
    for p,q in ((16,20),(17,19),(18,18)):
        maximum=p*q-308;endpoint_min=10**9;intersection_min=10**9
        for missing in range(maximum+1):
            for side,other in ((p,q),(q,p)):
                available_good=side-missing//4-1
                # At most three non-neighbours for each of two good vertices,
                # and four previously used vertices on the opposite side.
                intersection_min=min(intersection_min,available_good-6-4)
                for degree in range(max(1,other-missing),other+1):
                    remaining=missing-(other-degree)
                    good_neighbours=degree-remaining//4-1
                    assert good_neighbours>=1
                    endpoint_min=min(endpoint_min,good_neighbours);degree_cases+=1
        assert intersection_min>=1
        degree_rows.append(dict(parts=[p,q],maximum_missing=maximum,minimum_good_neighbour_choices=endpoint_min,minimum_last_intersection=intersection_min))
    return dict(quasi_complete_K5_fixed_endpoint_cases=cases,K4_counterexample_checked=True,dense_bipartite_degree_cases=degree_cases,degree_rows=degree_rows)

def main():
    if sys.flags.optimize:raise SystemExit('Use Python without -O.')
    global_budget=partition_budget(48,35)
    assert global_budget['cap']==378
    floors=[];circumferences=[]
    for order in range(36,50):
        floor=392-partition_budget(49-order,49)['cap'];floors.append(floor)
        circumferences.append(max(k for k in range(13,order+1) if floor>kopylov(order,k)))
        assert max(2*order-g+extremal(order-g) for g in range(15,order+1,2))<floor
    assert floors==[323,325,326,337,347,356,364,371,377,382,386,389,391,392]
    assert circumferences==[22,22,21,22,22,21,20,20,20,20,20,20,20,18]
    no12_36=partition_budget(13,14,(12,));no12_37=partition_budget(12,13,(12,))
    assert no12_36['cap']==63 and no12_37['cap']==59
    equality37=partition_budget(12,13);assert equality37['cap']==67
    assert equality37['profiles']==[(12,2)]
    stability=[]
    for stable_size in (22,21):
        beta=Fraction(26-stable_size,13);assert 0<beta<=Fraction(6,13)
        pairs=[(a,stable_size-1-a) for a in range(1,(stable_size-1)//2+1) if a>13*(1-beta)-1 and stable_size-1-a<13]
        stability.append(dict(stable_size=stable_size,beta=str(beta),pairs=pairs))
    assert stability[0]['pairs']==[(9,12),(10,11)]
    assert stability[1]['pairs']==[(8,12),(9,11),(10,10)]
    result=dict(status='PASS',scope='Conditional initial reductions only; no complete C13 or master certification',
      global_block_budget=global_budget,block_floors=floors,circumference_lower_bounds=circumferences,
      without_K12_at36=no12_36,without_K12_at37=no12_37,equality37=equality37,
      stability_parameters=stability,chord_witnesses=chord_checks(),prescribed_paths=prescribed_path_checks(),
      external_theorem_proofs_replayed=False,full_written_graph_audit_complete=False)
    print(json.dumps(result,ensure_ascii=False,indent=2))

if __name__=='__main__':main()

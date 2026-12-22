"""Certify the three paired attachment budgets using fixed path windows."""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
PRIOR = run_path(str(ROOT/'verifier-c13-49-quatre-pentagones.py'))
INHERITED = PRIOR['PRIOR']['INHERITED']
path_order = PRIOR['PRIOR']['PREVIOUS']['path_order']
bits = run_path(str(ROOT/'verifier-c13-49-fenetres-coupe-unique.py'))['bits']


def check_packs(pentagons, cross_edges, packs):
    adjacency = [0]*(5*pentagons)
    edges = [(5*s+i,5*s+(i+1)%5) for s in range(pentagons) for i in range(5)]
    for u,v in [*edges,*cross_edges]:
        adjacency[u] |= 1<<v
        adjacency[v] |= 1<<u
    paths = [[0]*12 for _ in adjacency]

    def mark(start,at,used,length):
        paths[start][length] |= 1<<at
        for y in bits(adjacency[at]&~used):
            mark(start,y,used|(1<<y),length+1)

    for anchor in range(len(adjacency)):
        mark(anchor,anchor,1<<anchor,0)
    signatures = tuple(sorted(
        (mask for mask in range(1<<len(adjacency))
         if all(not adjacency[a]&mask for a in bits(mask))),
        key=lambda x:(-x.bit_count(),x)))
    weights = [x.bit_count() for x in signatures]
    raw_cap = 2*pentagons
    assert weights[0]==raw_cap
    all_choices = (1<<len(signatures))-1
    at_least = [sum(1<<i for i,w in enumerate(weights) if w>=d)
                for d in range(raw_cap+1)]

    @cache
    def compatible(distance,index):
        if distance>11:
            return all_choices
        forbidden = 0
        for anchor in bits(signatures[index]):
            forbidden |= paths[anchor][11-distance]
            if distance==1:
                forbidden |= 1<<anchor
        return sum(1<<i for i,signature in enumerate(signatures) if not signature&forbidden)

    @cache
    def validates(positions,cap):
        @cache
        def reaches(domains,required):
            if not domains:
                return required<=0
            first,*rest = domains
            maximum = sum(weights[(mask&-mask).bit_length()-1] for mask in domains)
            if maximum<required:
                return False
            available_elsewhere = maximum-weights[(first&-first).bit_length()-1]
            at = len(positions)-len(domains)
            for i in bits(first&at_least[max(0,required-available_elsewhere)]):
                next_domains = tuple(mask & compatible(positions[j]-positions[at],i)
                                     for j,mask in enumerate(rest,at+1))
                if all(next_domains) and reaches(next_domains,required-weights[i]):
                    return True
            return False

        return not reaches((all_choices,)*len(positions),cap+1)

    savings = {}
    for length,family in packs.items():
        path = int(length)
        occupied = [x for positions,_ in family for x in positions]
        assert len(set(occupied))==len(occupied) and all(0<=x<path for x in occupied)
        for positions,saving in family:
            assert 2<=len(positions)<=6 and positions==sorted(positions)
            assert 0<saving<=raw_cap*len(positions)
            offsets = tuple(x-positions[0] for x in positions)
            assert validates(offsets,raw_cap*len(positions)-saving), (cross_edges,length,positions,saving)
        savings[path] = sum(saving for _,saving in family)
    return savings


def cut_triples():
    for a,b,c in combinations_with_replacement(range(11),3):
        if a+b+c>20:
            continue
        if (c==8 and a+b>8) or (c>=9 and a+b>6):
            continue
        if b==c==7 and a>=2:
            continue
        yield a,b,c


def verify():
    packs = json.loads((ROOT/'certificat-c13-trois-pentagones-fenetres.json').read_bytes())
    individual = check_packs(1,(),packs['single'])
    edge = check_packs(2,((0,5),),packs['edge'])
    strong = [check_packs(2,((0,6),(0,9),(i,5+j)),packs[f'{i}:{j}'])
              for i,j in product((1,2),(0,2))]
    triples = list(cut_triples())
    rows = []
    for profile in PRIOR['verify']()['survivors']:
        if tuple(profile['cycles'])!=(5,5,5):
            continue
        a,b = profile['sides']
        defects = profile['defects']
        path = path_order(a,b,defects)
        one = min(2*(a+b)-individual[path],INHERITED['attachment_ceiling']((5,),a,b,defects))
        two = min(2*one,4*(a+b)-edge[path])
        six = min(two,4*(a+b)-min(x[path] for x in strong))
        bounds = []
        for sizes in triples:
            paired = [2*one if c==0 else two if c<6 else six for c in sizes]
            attachments = min(3*one,sum(paired)//2,min(paired)+one)
            bounds.append((a*b-defects+15+sum(sizes)+attachments,sizes))
        upper,sizes = max(bounds)
        assert upper<392
        rows.append(dict(sides=[a,b],defects=defects,path_order=path,
                         ceiling=upper,tight_cut_sizes=sizes))
    assert len(rows)==91 and max(row['ceiling'] for row in rows)==391
    return dict(authored_by='EPISTEME',order=49,required=392,excluded_profiles=len(rows),
                remaining_profiles=0,max_ceiling=391,cut_triples=len(triples),
                by_sides=dict(Counter(f"{r['sides'][0]}+{r['sides'][1]}" for r in rows)),rows=rows)


if __name__=='__main__':
    print(json.dumps(verify(),indent=2))

"""Check the two new attachment bounds on the order-49 profiles."""

from itertools import combinations
import json
from pathlib import Path
from runpy import run_path


ROOT=Path(__file__).parent
PREVIOUS=run_path(str(ROOT/'verifier-c13-49-quatre-pentagones.py'))
QUATRE=PREVIOUS['PRIOR']
CUTS=QUATRE['CUTS']
INHERITED=QUATRE['INHERITED']


def check_core_paths():
    certificate=json.loads((ROOT/'certificat-c13-coeurs-neuf-chemins.json').read_bytes())
    assert certificate['lengths']==[6,7,9]
    descriptions=[([0,1,2,3],3),([0,1,0,1],3),([0,1,0,4],2)]
    assert [(c['centres'],c['anchor']) for c in certificate['cores']]==descriptions
    for core in certificate['cores']:
        edges={frozenset((5*side+i,5*side+(i+1)%5)) for side in (0,1) for i in range(5)}
        edges.update(frozenset((i+1,5+(c+offset)%5))
                     for i,c in enumerate(core['centres']) for offset in (-1,1))
        edges.add(frozenset((0,5+core['anchor'])))
        assert len(edges)==19
        assert len(core['paths'])==45
        for a,b in combinations(range(10),2):
            paths=core['paths'][f'{a}{b}']
            for length,encoded in zip(certificate['lengths'],paths,strict=True):
                path=list(map(int,encoded))
                assert len(path)==len(set(path))==length+1 and (path[0],path[-1])==(a,b)
                assert all(frozenset(edge) in edges for edge in zip(path,path[1:]))


def small_cut_cap(a,b,defects):
    cap=4*(a+b)
    for left,right in ((a,b),(b,a)):
        for f in range((right-6)//2+1):
            helpers=left-defects//(f+1)
            if helpers<6:
                continue
            for g in range((left-5)//2+1):
                if right-defects//(g+1)<6:
                    continue
                cost_left=right-(f+3)+1
                cost_right=left-max(left-helpers+2,g+2)+1
                if min(cost_left,cost_right)<1:
                    continue
                local=0
                for u in range(min(left,defects//cost_left)+1):
                    for v in range(min(right,defects//cost_right)+1):
                        if u*cost_left+v*cost_right-u*v>defects:
                            continue
                        x,y=left-u,right-v
                        if max(x,y)>=18 or x==y==17:
                            continue
                        good=4 if max(x,y)==17 else 2*max(x,y,2)
                        local=max(local,4*(u+v)+good)
                cap=min(cap,local)
    return cap


def good_degree(a,b,defects,usable_degree):
    if usable_degree==a:
        return b+1
    missing=a-usable_degree+1
    return min(b+1,max(2,1+(defects-b+missing)//(missing-1)))


def large_cut_cap(a,b,defects):
    cap=4*(a+b)
    for usable_b in range((a+4)//2,a+1):
        for usable_a in range((b+4)//2,b+1):
            assert 2*usable_b-a>=3 and 2*usable_a-b>=3
            rectangle=(usable_a-2)*(usable_b-2)+(a-usable_b)+(b-usable_a)-1
            cross=rectangle>defects
            cost_a=b-good_degree(a,b,defects,usable_b)+1
            cost_b=a-good_degree(b,a,defects,usable_a)+1
            local=0
            for u in range(a+1):
                for v in range(b+1):
                    if max(u*cost_a,v*cost_b,u*cost_a+v*cost_b-u*v)>defects:
                        continue
                    left,right=a-u,b-v
                    good=min(4*left,max(left,4))+min(4*right,max(right,4))
                    if cross:
                        good=min(good,20)
                    local=max(local,4*(u+v)+good)
            cap=min(cap,local)
    return cap


def verify():
    check_core_paths()
    prior=PREVIOUS['verify']()
    kept,excluded,rows=[],[],[]
    for row in prior['survivors']:
        if tuple(row['cycles'])!=(5,5):
            kept.append(row)
            continue
        a,b=row['sides']
        assert (a,b)==(19,20)
        defects=row['defects']
        order=QUATRE['PREVIOUS']['path_order'](a,b,defects)
        separate=INHERITED['attachment_ceiling']((5,5),a,b,defects)
        low=small_cut_cap(a,b,defects)
        high=large_cut_cap(a,b,defects)
        caps=[]
        for cut in range(11):
            inherited=min(CUTS['two_pentagon_attachments'](a,b,defects,min(cut,2),orientation)
                          for orientation in (False,True))
            windows=4*(a+b)-QUATRE['window_saving'](order,cut)
            anchors=low if cut<=1 else high if cut>=9 else 4*(a+b)
            caps.append(a*b-defects+10+cut+min(inherited,windows,separate,anchors))
        ceiling=min(row['ceiling'],max(caps))
        rows.append(dict(defects=defects,cap_by_cut=caps,ceiling=ceiling))
        if ceiling<prior['required']:
            excluded.append(dict(row,ceiling=ceiling))
        else:
            kept.append(dict(row,ceiling=ceiling))
    assert len(rows)==57 and len(excluded)==7 and len(kept)==141
    assert max(row['ceiling'] for row in excluded)==391
    assert [r['defects'] for r in excluded]==[52,53,54,56,57,72,74]
    return dict(authored_by='EPISTEME',order=prior['order'],required=prior['required'],
                prior_profiles=prior['remaining_profiles'],evaluated_two_pentagon_profiles=len(rows),
                excluded=len(excluded),excluded_ceiling=391,remaining_two_pentagon_profiles=50,
                remaining_profiles=len(kept),budgets=rows,exclusions=excluded,survivors=kept)


if __name__=='__main__':
    print(json.dumps(verify(),indent=2))

"""Check the remaining extreme cuts between two pentagons of C13."""

from collections import Counter
from functools import cache
import json
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
PRIOR = run_path(str(ROOT/'verifier-c13-49-derniers-couples-intermediaires.py'))
DEGREE = PRIOR['degree_for_usable']


def semi_loss(count, zero_limit):
    # If any group has a vertex with two attachments, only that
    # group can attach. Otherwise the contribution is at most count.
    return 4*count-min(4*count,max(count,4*zero_limit))


@cache
def coupled_cap(a,b,defects,cut):
    ceiling=4*(a+b)
    for la in range(12,17):
        for lb in range(11,16):
            if min(a-defects//(b-la+1),b-defects//(a-lb+1))<3:
                continue
            if not (la>=DEGREE(a,b,defects,lb,1) or lb>=DEGREE(b,a,defects,la,1)):
                continue
            if cut==1:
                ha=max(13,la,b+4-la,(b+7)//2)
                hb=max(13,lb,a+4-lb,(a+7)//2)
                if min(a-defects//(b-ha+1),b-defects//(a-hb+1))<6:
                    continue
            ca=b-DEGREE(a,b,defects,lb,2)+1
            cb=a-DEGREE(b,a,defects,la,2)+1
            ca0=b-DEGREE(a,b,defects,lb,1)+1
            cb0=a-DEGREE(b,a,defects,la,1)+1
            upper=0
            for u in range(a+1):
                for v in range(b+1):
                    good_a,good_b=a-u,b-v
                    if cut==1 and (max(good_a,good_b)>=18 or good_a==good_b==17):
                        continue
                    for h in range(min(u,a-lb)+1):
                        left=u*ca+h*(ca0-ca)
                        if left>defects:
                            continue
                        for k in range(min(v,b-la)+1):
                            right=v*cb+k*(cb0-cb)
                            if max(right,left+right-u*v)>defects:
                                continue
                            if cut==1:
                                plain=4*(u+v)
                                if max(good_a,good_b)==17:
                                    limit=plain+4
                                else:
                                    adv_a=max(0,max(a-h,2)-2*(u-h)) if good_a else 0
                                    adv_b=max(0,max(b-k,2)-2*(v-k)) if good_b else 0
                                    limit=plain+max(4,adv_a,adv_b,adv_a+adv_b)
                            else:
                                drop_a=semi_loss(u-h,a-lb)
                                drop_b=semi_loss(v-k,b-la)
                                plain=4*(u+v)-drop_a-drop_b
                                use_a=4*(h+v)+max(a-h,4)-drop_b if good_a else 0
                                use_b=4*(u+k)+max(b-k,4)-drop_a if good_b else 0
                                both=4*(h+k)+min(20,a+b-h-k) if good_a and good_b else 0
                                limit=max(plain,use_a,use_b,both)
                            upper=max(upper,limit)
            ceiling=min(ceiling,upper)
    return ceiling


def verify():
    preceding=PRIOR['verify']()
    ancestor=PRIOR['PRIOR']['PREVIOUS']['verify']()
    rows={row['defects']:row for row in ancestor['budgets']}
    closed=set(preceding['closed_profiles'])
    excluded, remaining = [],[]
    before, after = Counter(),Counter()
    for row in ancestor['survivors']:
        if tuple(row['cycles'])!=(5,5) or row['defects'] in closed:
            continue
        a,b=row['sides']
        assert (a,b)==(19,20)
        defects=row['defects']
        caps=rows[defects]['cap_by_cut']
        keep=[]
        for cut in (0,1,9,10):
            old=min(row['ceiling'],caps[cut])
            if old<preceding['required']:
                continue
            assert cut in (1,9,10)
            before[cut]+=1
            ceiling=min(old,a*b-defects+10+cut+coupled_cap(a,b,defects,cut))
            if ceiling<preceding['required']:
                excluded.append(dict(defects=defects,cut=cut,ceiling=ceiling))
            else:
                after[cut]+=1
                keep.append(cut)
        if keep:
            remaining.append(dict(defects=defects,cuts=keep))
    assert sum(before.values())-sum(after.values())==len(excluded)==71
    assert len(remaining)==13
    maximum=max(row['ceiling'] for row in excluded)
    assert maximum==391
    return dict(authored_by='EPISTEME',order=49,required=392,before=dict(before),after=dict(after),
                excluded_pairs=len(excluded),excluded_ceiling=maximum,prior_profiles=44,remaining_profiles=13,
                exclusions=excluded,residual=remaining)


if __name__=='__main__':
    print(json.dumps(verify(),indent=2))

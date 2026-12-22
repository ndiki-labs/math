"""Compare cycle-removal budgets with the opposite-part path and stability bounds."""

from collections import Counter
import json
from pathlib import Path
from runpy import run_path


WINDOWS = run_path(str(Path(__file__).with_name('verifier-c13-ordre48-suites.py')))
CUTS = WINDOWS['CUTS']
SIDES = WINDOWS['SIDES']
ORDER = 49
REQUIRED = 392


def same_side_good(side, other, defects):
    if side < 5:
        return 0
    helper_defect = defects // (side-4)
    if other-2*helper_defect < 4:
        return 0
    return max(0, side-defects//(other-helper_defect-1))


def good_with_one_better_helper(side, other, defects):
    best = 0
    for f in range(max(0,(other-3)//2+1)):
        if side-defects//(f+1)<5:
            continue
        if other-2*f==3 and (f==0 or side-defects//f<3):
            continue
        best = max(best,side-defects//(other-f-1))
    return best


def exceeds_independence(good, untouched):
    # Triangle-free graphs on 3, 6 or 9 vertices contain stable sets
    # of size at least 2, 3 or 4, respectively.
    return (good >= 19 or (good >= 18 and untouched >= 6)
            or (good >= 17 and untouched >= 9))


def bound_for_helpers(left, right, defects, left_defect, right_defect, cycles):
    largest = None
    untouched = sum(length-2 for length in cycles)
    for bad_left in range(min(left, defects//left_defect)+1):
        for bad_right in range(min(right, defects//right_defect)+1):
            if bad_left*left_defect + bad_right*right_defect - bad_left*bad_right > defects:
                continue
            good_left, good_right = left-bad_left, right-bad_right
            if exceeds_independence(max(good_left,good_right),untouched):
                continue
            attachments_left = min(2*good_left,max(good_left,2))
            attachments_right = min(2*good_right,max(good_right,2))
            cap = max(attachments_left,attachments_right)+2*(bad_left+bad_right)
            largest = cap if largest is None else max(largest,cap)
    return largest


def joint_attachments(a, b, defects, cycles):
    cap = 2*(a+b)*len(cycles)
    if max(cycles)>9:
        return cap
    for left, right in ((a,b),(b,a)):
        for f in range(max(0,(right-6)//2+1)):
            helpers_left = left-defects//(f+1)
            if helpers_left < 6:
                continue
            for g in range(max(0,(left-5)//2+1)):
                helpers_right = right-defects//(g+1)
                if helpers_right < 6:
                    continue
                threshold_left = f+3
                threshold_right = max(left-helpers_left+2,g+2)
                bad_left_defect = right-threshold_left+1
                bad_right_defect = left-threshold_right+1
                if min(bad_left_defect,bad_right_defect)<1:
                    continue
                local = bound_for_helpers(left,right,defects,
                                          bad_left_defect,bad_right_defect,cycles)
                if local is None:
                    return None
                cap = min(cap,local*len(cycles))
    return cap


def inherited_ceiling(cycles, a, b, defects, saved):
    size = a+b
    count = len(cycles)
    pentagons = cycles.count(5)
    edges = a*b-defects
    cuts = CUTS['cycle_budget'](cycles)
    base = edges+cuts+2*size*count
    cross = SIDES['cross_cut'](a,b,defects)
    cap = min(base-count*saved,edges+cuts+sum(cross if g<=9 else 2*size for g in cycles))
    if edges>4*size:
        cap = min(cap,base-2*pentagons)
    if pentagons==count:
        pairs = CUTS['disjoint_endpoint_pairs'](size,edges)
        cap = min(cap,edges+5*count+2*size*count+CUTS['cuts_less_attachment_loss'](count,pairs))
    if cycles==(5,5) and cap>=REQUIRED:
        cut_caps = []
        for cut in (0,1,10):
            support = min(CUTS['two_pentagon_attachments'](a,b,defects,cut,mode) for mode in (True,False))
            cut_caps.append(min(cap,edges+10+cut+support))
        cap = max(cut_caps)
    good_left = same_side_good(a,b,defects)
    good_right = same_side_good(b,a,defects)
    loss = pentagons*(max(0,good_left-1)+max(0,good_right-1))
    path = WINDOWS['path_order'](a,b,edges)
    if path:
        loss = max(loss,WINDOWS['window_gain'](pentagons,path))
    return min(cap,base-loss)


def verify():
    size = ORDER-5
    frontier = [(size,REQUIRED-5-2*size,(5,))]
    before, intermediate, after, independence = Counter(), Counter(), Counter(), Counter()
    survivors = []
    ceilings = []
    while frontier:
        size, floor, cycles = frontier.pop()
        cut_budget = CUTS['cycle_budget'](cycles)
        for a in range(max(0,size-20),size//2+1):
            b = size-a
            max_defects = min(a*b,a*b-floor,a*b+cut_budget+2*size*len(cycles)-REQUIRED)
            if max_defects<0:
                continue
            savings = (SIDES['same_side_savings'](a,b,max_defects) if max(cycles)<=11
                       else dict.fromkeys(range(max_defects+1),0))
            for defects, saved in savings.items():
                inherited = inherited_ceiling(cycles,a,b,defects,saved)
                if inherited<REQUIRED:
                    continue
                before[cycles] += 1
                attach = joint_attachments(a,b,defects,cycles)
                if attach is None:
                    independence[cycles] += 1
                    continue
                cap = min(inherited,a*b-defects+cut_budget+attach)
                if cap>=REQUIRED:
                    intermediate[cycles] += 1
                left = good_with_one_better_helper(a,b,defects)
                right = good_with_one_better_helper(b,a,defects)
                short_cycles = sum(length<=9 for length in cycles)
                loss = short_cycles*(max(0,left-1)+max(0,right-1))
                cap = min(cap,a*b-defects+cut_budget+2*size*len(cycles)-loss)
                if cap>=REQUIRED:
                    after[cycles] += 1
                    survivors.append(dict(cycles=cycles,sides=[a,b],defects=defects,ceiling=cap))
                else:
                    ceilings.append(cap)
        for girth in range(cycles[-1],size+1,2):
            rest = size-girth
            if girth!=13 and floor<=girth+2*rest+rest*rest//4:
                frontier.append((rest,floor-girth-2*rest,cycles+(girth,)))
    assert sum(before.values())==885 and sum(intermediate.values())==666 and sum(after.values())==591
    assert before[5,5,5,7]==1 and after[5,5,5,7]==0
    assert max(ceilings)==391
    return dict(authored_by='EPISTEME',order=ORDER,required=REQUIRED,
                initial_profiles=sum(before.values()),joint_profiles=sum(intermediate.values()),
                remaining_profiles=sum(after.values()),
                independence_exclusions=sum(independence.values()),edge_exclusions=len(ceilings),
                excluded_ceiling=max(ceilings),
                by_sequence=[dict(cycles=key,initial=n,remaining=after[key])
                             for key,n in sorted(before.items())],survivors=survivors)


if __name__ == '__main__':
    print(json.dumps(verify(),indent=2))

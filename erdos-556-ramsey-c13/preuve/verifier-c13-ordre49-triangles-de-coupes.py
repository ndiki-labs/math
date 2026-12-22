"""Reduce the order-49 budgets using triangles of cuts among pentagons."""

from collections import Counter
from itertools import combinations
import json
from math import comb
from pathlib import Path
from runpy import run_path


PRIOR = run_path(str(Path(__file__).with_name('verifier-c13-ordre49-chemins.py')))
CUTS = PRIOR['CUTS']
SIDES = PRIOR['SIDES']
WINDOWS = PRIOR['WINDOWS']


def pentagon_cut_table(maximum):
    intermediate = [0,0]
    general = [0,0]
    for count in range(2,maximum+1):
        intermediate.append(max(5*comb(count,2),7+11*(count-2)+intermediate[count-2]))
        general.append(max(intermediate[count],10+10*(count-2)+general[count-2]))
    return general


def attachment_ceiling(cycles, a, b, defects):
    size = a+b
    count = len(cycles)
    pentagons = cycles.count(5)
    edges = a*b-defects
    total = 2*size*count
    cap = total
    if max(cycles)<=11:
        saved = SIDES['same_side_savings'](a,b,defects)[defects]
        cap = min(cap,total-count*saved)
    if edges>4*size:
        cap = min(cap,total-2*pentagons)
    left = PRIOR['good_with_one_better_helper'](a,b,defects)
    right = PRIOR['good_with_one_better_helper'](b,a,defects)
    saved = sum(length<=9 for length in cycles)*(max(0,left-1)+max(0,right-1))
    cap = min(cap,total-saved)
    cap = min(cap,sum(SIDES['cross_cut'](a,b,defects) if length<=9 else 2*size
                      for length in cycles))
    path = WINDOWS['path_order'](a,b,edges)
    windows = (WINDOWS['window_counts'](window,path) for window in WINDOWS['groups'](path))
    pairs = max((triples+long for triples, _, long in windows),default=0)
    cap = min(cap,total-pentagons*pairs)
    joint = PRIOR['joint_attachments'](a,b,defects,cycles)
    assert joint is not None
    return min(cap,joint)


def verify():
    prior = PRIOR['verify']()
    table = pentagon_cut_table(49//5)
    before, after = Counter(), Counter()
    survivors, excluded = [], []
    for row in prior['survivors']:
        cycles = tuple(row['cycles'])
        a,b = row['sides']
        defects = row['defects']
        before[cycles] += 1
        between = sum(CUTS['cycle_budget'](pair)-sum(pair)
                      for pair in combinations(cycles,2) if pair!=(5,5))
        joint_cut = min(CUTS['cycle_budget'](cycles),
                        sum(cycles)+table[cycles.count(5)]+between)
        credit = attachment_ceiling(cycles,a,b,defects)
        ceiling = min(row['ceiling'],a*b-defects+joint_cut+credit)
        if ceiling < prior['required']:
            excluded.append(ceiling)
        else:
            after[cycles] += 1
            survivors.append(dict(row,ceiling=ceiling))
    assert len(excluded)==330 and len(survivors)==261 and max(excluded)==391
    assert all(before[(5,)*count]>0 and not after[(5,)*count] for count in (5,7,8))
    return dict(authored_by='EPISTEME',order=prior['order'],required=prior['required'],
                prior_profiles=prior['remaining_profiles'],excluded=len(excluded),
                excluded_ceiling=max(excluded),remaining_profiles=len(survivors),
                pentagon_cut_ceiling=table,
                by_sequence=[dict(cycles=g,prior=n,remaining=after[g]) for g,n in sorted(before.items())],
                survivors=survivors)


if __name__=='__main__':
    print(json.dumps(verify(),indent=2))

"""Check the last ear profiles with a joint marked and unmarked cut budget."""

from functools import cache
import json
from math import comb
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
EXCESS = run_path(str(ROOT / 'verifier-c13-clique6-excedent-attaches.py'))
c = EXCESS['COMPONENTS']
r = EXCESS['RETURNS']


def turan6(size):
    k, r = divmod(size, 6)
    return comb(size,2) - 6*comb(k,2)-r*k

@cache
def short(size):
    return max((min(turan6(order), max(55+2*(order-11),21+6*(order-7)) if order>=13 else comb(order,2))
                +short(size-order+1) for order in range(2,size+1)), default=0)

@cache
def attachment_cap(vertices, edges, marks):
    choices = []
    for size in range(vertices, 11, -1):
        if edges<=short(size):
            return marks*vertices
        if edges>size*size//4:
            break
        options=[]
        for small in range(size//2+1):
            large=size-small
            missing=small*large-edges
            if missing<0:
                continue
            bounds=[]
            for side in range(6,small+1):
                allowed=(side-2)//2
                exceptional=missing//(allowed+1)
                if small-exceptional>=side:
                    proper=size-2*missing//(allowed+1)
                    bounds.append(marks*(vertices-proper)+max(marks, large))
            options.append(min(bounds,default=marks*vertices))
        choices.append(max(options,default=marks*vertices))
        if edges>(size-1)**2//4+1:
            break
        edges-=(size+1)//3
    else:
        return marks*vertices
    return min(marks*vertices,max(choices,default=0))

@cache
def light_depth(marked,light):
    outside=marked+light
    cases=[]
    for rich, cap in c['marked_caps'](marked):
        remaining=outside-6*rich
        cut=2*remaining-(4 if remaining>=4 else 0)
        cases.append((rich,cap,cut,0,0,r['light_cap'](light)))
    for components in range(1,min(marked,light)//3+1):
        for core in range(3*components,light+1):
            light_limit=c['light_core_cap'](light,core,components)
            for attached in range(marked-2):
                residual=marked-3-attached
                incident=3 if attached==1 else attached
                for rich, cap in c['marked_caps'](residual):
                    if 3*components+6*rich>marked:
                        continue
                    cut_base=2*outside+core-6*components
                    for edges in range(cap+1):
                        reserve=c['reserve_credit'](residual,edges,light-core) if components==1 else 0
                        cut=cut_base-max(12*rich,reserve)
                        cases.append((rich,3+incident+edges,cut,components,core,light_limit))
    # Equal sizes leave only the nondominated comparisons for edge bounds.
    maxima={}
    for rich,e,cut,components,core,limit in cases:
        label=(rich,cut,components,core,limit)
        maxima[label]=max(e,maxima.get(label,0))
    return [(rich,e,cut,components,core,limit) for (rich,cut,components,core,limit),e in maxima.items()]

@cache
def detailed(marked,light,ceiling,shape,short_return):
    result={}
    for rich, marked_cap, cut_cap, components, core, light_limit in light_depth(marked, light):
        marked_credit_core = 3*components+18*rich
        light_credit_core = 3*core
        if not short_return and shape in (2,3) and rich:
            continue
        if shape==2 and not short_return:
            marked_cap=min(marked_cap,marked//2)
            cut_cap=min(cut_cap,light)
            if components:
                continue
        if shape==3 and not short_return:
            marked_cap=0
        bound=min(marked*light,cut_cap,ceiling)
        for a in range(12*rich,min(marked_cap,ceiling)+1):
            if shape==3 and short_return and not a:
                continue
            for cut in range(3*core,bound+1):
                four=max(6*rich,r['four_edge_endpoints'](marked,light,a,cut)) if marked else 0
                if shape == -1:
                    mc=four+12*rich
                elif shape<=1:
                    mc=3*four
                else:
                    two=r['two_edge_endpoints'](marked,a,light,cut)
                    mc=max((marked if shape==4 else 0)+min(2,shape-1)*two,
                           3*four+(marked-four if shape==4 else 0))
                for b in range(min(light_limit,ceiling-a-cut)+1):
                    if cut > attachment_cap(light,b,marked):
                        continue
                    total=a+b+cut
                    gain=max(mc,marked_credit_core)+max(light_credit_core,r['light_credit'](shape,marked,light,b,cut))
                    result[total]=min(gain,result.get(total,gain))
    return result

def compare(order, length, multiple, endpoints):
    exterior = order - 6
    outside = exterior - length - 1
    light = outside - multiple
    first = (8, 7, 2)[endpoints]
    bonus = min(outside + 1, light + min(2, multiple) + 1, (9, 5, 3)[endpoints])
    original_incidence = 25 + exterior + 4 * outside + first + 4 * (multiple + endpoints) + bonus
    remainder = c['long_cap'](exterior, outside, multiple, endpoints) - original_incidence
    endpoint_credit = 4 if length == 11 and endpoints == 2 else 0
    base = 15 + length + first + 4 * (endpoints + outside + multiple) + 4 - endpoint_credit
    no_path_two = multiple // 2 + light + r['light_cap'](light)
    independent_cap = r['PRESCRIBED']['INDEPENDENT'](outside, multiple)
    scenarios = [
        (-1, 0, remainder, 0, False),
        (0, 1, remainder, 0, False),
        (1, 3, remainder, 0, False),
        (2, 4, min(remainder, no_path_two), 0, False),
        (3, 6, min(remainder, independent_cap), 0, False),
        (4, 8, remainder, multiple, True),
    ]
    if multiple >= 2:
        scenarios.extend(((2, 4, remainder, 2, True), (3, 6, remainder, 2, True)))
    ceilings = []
    for shape, chords, cap, credit, short_return in scenarios:
        for edges, gain in detailed(multiple, light, cap, shape, short_return).items():
            paths_gain = r['prescribed_credit'](outside, edges, multiple, credit, endpoints)
            ceilings.append(base + chords + edges - max(paths_gain, gain))
    return max(ceilings)


def check_order():
    before = EXCESS['check_order']()
    case, = before['cases']
    rows = [dict(multiple=row['multiple'], endpoints=row['endpoints'],
                 ceiling=compare(49, case['length'], row['multiple'], row['endpoints']))
            for row in case['surviving']]
    assert len(rows) == 10 and max(row['ceiling'] for row in rows) == 391 < before['floor']
    return dict(order=49, floor=before['floor'], cases=[dict(length=11, prior=len(rows), removed=rows, surviving=[])])


if __name__ == '__main__':
    print(json.dumps(dict(authored_by='EPISTEME', orders=[check_order()]), indent=2))

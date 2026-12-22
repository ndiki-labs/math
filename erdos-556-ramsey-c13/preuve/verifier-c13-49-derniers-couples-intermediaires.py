"""Verify the last 94 intermediate cuts through usable neighbours and one fixed window."""

from collections import Counter
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
PRIOR = run_path(str(ROOT/'verifier-c13-49-coupes-intermediaires.py'))


def degree_for_usable(a, b, defects, threshold, count):
    return next((d for d in range(count,b+1)
                 if b-d+(d-count+1)*(a-threshold+1)>defects), b+1)


def attachments(a, b, defects):
    usable_a, usable_b, high = 12, 11, 13
    assert min(a-defects//(b-high+1), b-defects//(a-high+1)) >= 6
    assert min(2*usable_b-a, 2*usable_a-b) >= 3
    assert min(usable_b+high-a, usable_a+high-b) >= 4
    assert min(2*high-a, 2*high-b) >= 6
    assert usable_a >= degree_for_usable(a,b,defects,usable_b,1)
    cost_a = b-degree_for_usable(a,b,defects,usable_b,2)+1
    cost_b = a-degree_for_usable(b,a,defects,usable_a,2)+1
    zero_a = b-degree_for_usable(a,b,defects,usable_b,1)+1
    zero_b = a-degree_for_usable(b,a,defects,usable_a,1)+1

    best = 0
    for u in range(a+1):
        for v in range(b+1):
            # The zero-neighbour sets must miss each usable vertex
            # in the opposite part.
            for h in range(min(u,a-usable_b)+1):
                missing_a = u*cost_a+h*(zero_a-cost_a)
                if missing_a > defects:
                    continue
                for k in range(min(v,b-usable_a)+1):
                    missing_b = v*cost_b+k*(zero_b-cost_b)
                    if max(missing_b,missing_a+missing_b-u*v)>defects:
                        continue
                    none = 4*(u+v)
                    first = 4*(h+v)+max(a-h,4) if u<a else 0
                    second = 4*(u+k)+max(b-k,4) if v<b else 0
                    best = max(best,none,first,second)
    return best


def incompatible(first, second):
    left, colour_left = divmod(first,2)
    right, colour_right = divmod(second,2)
    return abs(left-right) in ({8,9} if colour_left == colour_right else {4,6,7})


def verify_window():
    tree = json.loads((ROOT/'certificat-c13-fenetre-27-coupe2.json').read_bytes())

    def check(node, available, bound):
        if 'cliques' in node:
            assert set(node) == {'cliques'}
            cliques = node['cliques']
            positions = [v for clique in cliques for v in clique]
            assert len(positions) == len(set(positions)) and set(positions) == available
            assert len(cliques) <= bound
            assert all(clique and all(incompatible(x,y) for x,y in combinations(clique,2))
                       for clique in cliques)
            return 1
        assert set(node) == {'vertex','include','exclude'}
        vertex = node['vertex']
        assert vertex in available
        remaining = available-{vertex}
        with_vertex = {other for other in remaining if not incompatible(vertex,other)}
        return 1+check(node['include'],with_vertex,bound-1)+check(node['exclude'],remaining,bound)

    positions, maximum = 27, 19
    nodes = check(tree,set(range(2*positions)),maximum)
    assert nodes == 21
    # At most one attachment per label, plus one extra when doubled.
    return positions,maximum,nodes


def verify():
    prior = PRIOR['verify']()
    initial = PRIOR['PREVIOUS']['verify']()
    rows = {row['defects']: row for row in initial['budgets']}
    old_exclusions = {(row['defects'],row['cut']) for row in prior['exclusions']}
    positions, doubles, nodes = verify_window()
    excluded, whole_profiles, counts = [], [], Counter()
    for row in initial['survivors']:
        if tuple(row['cycles']) != (5,5):
            continue
        a, b = row['sides']
        assert (a,b) == (19,20)
        d = row['defects']
        caps = rows[d]['cap_by_cut']
        live = [c for c in range(2,9) if min(row['ceiling'],caps[c])>=392
                and (d,c) not in old_exclusions]
        if not live:
            continue
        if d <= 102:
            cap = attachments(a,b,d)
            method = 'usable_neighbours'
        else:
            assert (d,live) == (122,[2])
            assert PRIOR['PREVIOUS']['QUATRE']['PREVIOUS']['path_order'](a,b,d) == positions
            cap = 2*positions+doubles+4*(a+b-positions)
            method = 'fixed_window_certificate'
        for cut in live:
            edges = a*b-d+10+cut+cap
            assert edges < prior['required'], (d,cut,edges)
            excluded.append(dict(defects=d,cut=cut,ceiling=edges,method=method))
            counts[method] += 1
        if max(caps[:2]+caps[9:]) < prior['required']:
            whole_profiles.append(d)
    assert len(excluded) == sum(prior['middle_cases_after'].values()) == 94
    assert whole_profiles == [73,75,76,77,78,79]
    return dict(authored_by='EPISTEME', order=49, required=prior['required'], prior_pairs=len(excluded),
                excluded_pairs=len(excluded), remaining_pairs=0, methods=dict(counts),
                maximum_excluded=max(row['ceiling'] for row in excluded),
                closed_profiles=whole_profiles, remaining_two_pentagon_profiles=prior['remaining_profiles']-len(whole_profiles),
                window_nodes=nodes, window_double_cap=doubles, exclusions=excluded)


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))

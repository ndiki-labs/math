"""Rejouer les profils des ordres 48 et 49 et le nettoyage de la coupe du K4."""

from functools import cache
from itertools import combinations
import json
from math import comb
from pathlib import Path
from runpy import run_path
from sys import argv

ROOT = Path(__file__).parent
SMALL = "verifier-c13-petites-cliques-contacts-et-cordes.py"
K4 = run_path(str(ROOT / SMALL))
EAR, CLIQUE, rest = (K4[key] for key in ("EAR", "CLIQUE", "rest"))

@cache
def bipartite_stops(n, edges):
    # À chaque marche, soit le degré minimal suffit, soit un retrait est possible.
    stops = []
    for size in range(n, 12, -1):
        short = EAR["short_circumference"](CLIQUE, size)
        if edges <= short:
            return ()
        if edges > (size - 1) ** 2 // 4 + 1:
            stops.append((size, edges))
            return tuple(stops)
        degree = (size + 4) // 3
        boundary = max((rest(left) + rest(size + overlap - left)
                        for overlap in (0, 1) for left in range(degree + 1, size + overlap - degree)),
                       default=0)
        if edges <= boundary or 2 * degree < 13:
            return ()
        stops.append((size, edges))
        edges -= degree - 1
    return ()


def sum_from_two_groups(a, b, bound_a, bound_b, pair):
    if not a or not b:
        return bound_a + bound_b
    if a < b:
        a, b, bound_a, bound_b = b, a, bound_b, bound_a
    return min(bound_a + bound_b, b * pair + (a-b) * bound_a // a)


@cache
def bound_cleaned_sides(n, marks, low, high, a, b, even, odd):
    lights = n - marks
    best = -1
    for i in range(min(marks,a)+1):
        for j in range(max(0, a+b-lights-i), min(marks-i,b)+1):
            class_sizes = (a - i, i, b - j, j)
            allowed = tuple(size * limit for size,limit in zip(class_sizes,(low,high,low,high),strict=True))
            for u,v in combinations(range(4),2):
                if class_sizes[u] and class_sizes[v]:
                    cap=(even if u//2==v//2 else odd)[(u%2)+(v%2)]
                    if cap<0:
                        break
            else:
                local = [min(limit, size * even[2*(g%2)]//2) if size>=2 else limit
                         for g,(size,limit) in enumerate(zip(class_sizes,allowed,strict=True))]
                if min(local)<0:
                    continue
                left=sum_from_two_groups(a-i,i,local[0],local[1],even[1])
                right=sum_from_two_groups(b-j,j,local[2],local[3],even[1])
                # Sum all cross-pair constraints before combining the side bounds.
                cross=odd[0]*(a-i)*(b-j)+odd[1]*((a-i)*j+i*(b-j))+odd[2]*i*j
                if a>=b:
                    total=min(left+right,(cross+(a-b)*left)//a)
                else:
                    total=min(left+right,(cross+(b-a)*right)//b)
                best=max(best,total+high*(marks-i-j)+low*(lights-(a-i)-(b-j)))
    return best


@cache
def cap_with_prescribed_paths(n, edges, marks, low, high, even, odd):
    stops = bipartite_stops(n,edges)
    if not stops:
        return n*max(low,high)
    bounds=[]
    for size, floor in stops:
        for a in range(1,size//2+1):
            b=size-a
            D=a*b-floor
            if D<0:
                continue
            estimates=[]
            for order in range(6,a+1):
                tolerance=(order-2)//2
                bad=D//(tolerance+1)
                if a-bad>=order:
                    estimates.append(bound_cleaned_sides(n,marks,low,high,a-bad,b-bad,even,odd))
            if not estimates:
                return n*max(low,high)
            bounds.append(min(estimates))
    return max(bounds, default=-1)



@cache
def star_attachment_ceiling(n, edges, maximum):
    # Un sommet dans le niveau élevé ne voit que des sommets de degré un.
    valid = []
    for count in range(maximum + 1):
        if any(edges <= rest(n - count - leaves) + leaves + count // 2 for leaves in range(n - count + 1)):
            valid.append(count)
    return max(valid, default=0)


def cap_when_all_have_attachments(n, edges, marks, low, high, current, two):
    bound = sum(current)
    if not edges:
        return bound
    classes = (n - marks, marks)
    upper = (low, high)
    for level, size in enumerate(current, 1):
        if size != n:
            break
        impossible_returns = []
        for threshold in range(level + 1, len(current) + 1):
            starts = (classes[0] and low >= threshold, classes[1] and high >= threshold)
            possible = tuple(any(starts[i] and classes[j] - (i == j) > 0 and upper[j] >= level
                                 for i, j in ((0, 0), (0, 1), (1, 0), (1, 1)) if i + j == k)
                             for k in range(3))
            if all(not found or cap < level + threshold for cap, found in zip(two, possible, strict=True)):
                impossible_returns.append(threshold)
        if not impossible_returns:
            continue
        # Trois sommets ou plus sous le niveau donnent directement trois unités de perte.
        branch_bound = sum(current) - 3
        for removed in range(3):
            tightened = list(current)
            tightened[level - 1] = n - removed
            count = n - removed
            remaining_edges = max(0, edges - removed * count - comb(removed, 2))
            for threshold in impossible_returns:
                tightened[threshold-1] = star_attachment_ceiling(count, remaining_edges,
                                                                 min(count, current[threshold - 1]))
            branch_bound = max(branch_bound, sum(tightened))
        bound = min(bound, branch_bound)
    return bound

def bound_with_cleaned_cut(n, marks, low, high, caps, remotes, use_stars):
    strong = caps[-2:]
    caps = caps[:-2]

    # Reprendre le même budget d’arêtes et ajouter le plafond par coupe nettoyée.
    usable = (n - marks >= 2, 0 < marks < n, marks >= 2)
    short = EAR["short_circumference"](4, n)
    splits = K4["PREVIOUS"]["core_caps"](4, marks, n - marks)
    ceiling = min(rest(n), max(n * n // 4, short), max(u + v + w for _, _, u, v, w in splits))
    table = K4["levels"](n, marks, low, high, caps, ceiling)
    maximum = max(low if marks < n else 0, high if marks else 0)
    pair = max((cap for cap, valid in zip(caps[1], usable, strict=True) if valid), default=0)
    even_pair = max((cap for cap, valid in zip(caps[-1], usable, strict=True) if valid), default=0)
    losses = K4["return_loss"](n, marks, ceiling, low, high, remotes)
    total = (n - marks) * low + marks * high
    best = 0
    for edges in range(ceiling + 1):
        current = tuple(row[edges] for row in table)
        bound = min(sum(current), total - losses[edges])
        if use_stars:
            bound = min(bound, cap_when_all_have_attachments(n, edges, marks, low, high, current, caps[1]))
        if edges:
            bound = min(bound, K4["cap_at_pivot"](n, edges, maximum, pair, current))
        if edges > max((n - 1) ** 2 // 4 + 1, short):
            bound = min(bound, K4["cap_in_bipartite_remainder"](n, edges, even_pair, bound))
        if edges + bound > best:
            bound = min(bound, cap_with_prescribed_paths(n, edges, marks, low, high, *strong))
        best = max(best, edges + bound)
    return best


def verify(order, clique):
    if clique == 3:
        profile = run_path(str(ROOT / "verifier-c13-ordre47-retours-et-colonnes.py"))["profile"]
    else:
        implementation = run_path(str(ROOT / SMALL))
        profile = implementation["profile"]
        namespace = profile.__globals__
        namespace.update(CLIQUE=clique, CLIQUE_EDGES=comb(clique, 2), THRESHOLD=12 - clique,
                         CORE_DEGREE=(13 - clique) // 2)
    floor = 392 - comb(50 - order, 2)
    excluded, residual = [], []
    for length in range(11, order - clique):
        _, rows = EAR["ear_ceiling"](order, clique, length)
        for marks, initial in rows:
            ceiling = profile(order, length, marks, floor, depth=2, mark_credits=True)
            if ceiling is None:
                ceiling = profile(order, length, marks, floor, depth=3, mark_credits=True)
            if ceiling is None and (order, clique) == (48, 4):
                ceiling = cleaned_profile(order, length, marks, floor, depth=3, mark_credits=True, use_stars=False)
                if ceiling is None:
                    ceiling = cleaned_profile(order, length, marks, floor, depth=3, mark_credits=True)
            row = dict(length=length, marked=marks, initial_ceiling=initial)
            if ceiling is None:
                residual.append(row)
            else:
                assert ceiling < floor
                excluded.append(dict(**row, ceiling=ceiling))
    return dict(authored_by="EPISTEME", order=order, clique=clique, floor=floor,
                excluded=excluded, residual=residual)


def cleaned_profile(*args, use_stars=True, **kwargs):
    namespace = K4["profile"].__globals__
    budget = cleaned_budget_with_stars if use_stars else cleaned_budget_without_stars
    if namespace["remainder_budget"] is not budget:
        namespace["RETURN_LENGTHS"] = (*K4["RETURN_LENGTHS"], (2, 4, 6, 8, 10), (3, 5, 7, 9, 11))
        namespace["remainder_budget"] = budget
        K4["anchored_cap"].cache_clear()
    return K4["profile"](*args, **kwargs)


@cache
def cleaned_budget_without_stars(n, marks, low, high, restrictions, mark_credits):
    if not mark_credits:
        raise ValueError("Les retours vers les marques sont requis dans ce contrôle.")
    return bound_with_cleaned_cut(n, marks, low, high, *restrictions, False)


@cache
def cleaned_budget_with_stars(n, marks, low, high, restrictions, mark_credits):
    if not mark_credits:
        raise ValueError("Les retours vers les marques sont requis dans ce contrôle.")
    return bound_with_cleaned_cut(n, marks, low, high, *restrictions, True)


if __name__ == "__main__":
    if len(argv) != 3 or argv[1] not in ("48", "49") or argv[2] not in ("3", "4", "5"):
        raise SystemExit("Usage : verifier-c13-ordres48-49-budgets.py 48|49 3|4|5")
    print(json.dumps(verify(int(argv[1]), int(argv[2])), ensure_ascii=False, indent=2))

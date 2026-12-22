"""Check cut budgets after deleting short odd cycles for C13."""
from math import comb
import json


def stability(cycles):
    available = sum(g - 2 for g in cycles)
    triangle_free = max(size for order, size in ((1, 1), (3, 2), (6, 3), (10, 4), (15, 5), (21, 6))
                        if order <= available)
    return max((max(cycles) - 1) // 2, triangle_free)


def bipartite_budget(w, minimum, cycles):
    for a in range(max(0, w - 20), w // 2 + 1):
        b = w - a
        defects = a*b - minimum
        if defects < 0:
            continue
        assert min(cycles) >= 5 and max(cycles) <= 11
        first_degree, second_degree = (8, 8) if len(cycles) == 1 else (b//2+1, a//2+1)
        first_loss, second_loss = (b-5)//2, (a-5)//2
        if len(cycles) == 1:
            first_loss, second_loss = min(first_loss, 6), min(second_loss, 6)
        assert first_loss >= 0 and second_loss >= 0
        assert min(a - defects//(first_loss+1), b - defects//(second_loss+1)) >= 6
        assert min(first_degree-first_loss, second_degree-second_loss) >= 2
        stable = stability(cycles)
        for p in range(max(0, a+stable-20), a+1):
            for q in range(max(0, b+stable-20), b+1):
                first = p*(b-first_degree+1)
                second = q*(a-second_degree+1)
                least_defects = max(first, second, first+second-p*q)
                if least_defects > defects:
                    continue
                cut = w+p+q+int(a-p == 1)+int(b-q == 1)
                cycle_edges = sum(cycles)
                cross_cycles = sum(2*min(g,h) for i,g in enumerate(cycles) for h in cycles[i+1:])
                yield a*b - least_defects + cycle_edges + cross_cycles + len(cycles)*cut


def verify(order, initial):
    required = 392-comb(50-order,2)
    frontier = [(order,required,())]
    caps = []
    nonbipartite_tests = 0
    while frontier:
        w, minimum, cycles = frontier.pop()
        if cycles:
            assert minimum > 0
            caps.extend(bipartite_budget(w,minimum,cycles))
        girths = (initial,) if not cycles else range(cycles[-1],w+1,2)
        for girth in girths:
            if girth == 13:
                continue
            if cycles and minimum > 2*w-girth+(w-girth)**2//4:
                continue
            nonbipartite_tests += 1
            frontier.append((w-girth,minimum-girth-2*(w-girth),cycles+(girth,)))
    assert caps and max(caps) < required, (order,initial,required,max(caps))
    return dict(order=order,girth=initial,ceiling=max(caps),required=required,
                profiles=len(caps),cycle_deletions=nonbipartite_tests)


if __name__ == '__main__':
    print(json.dumps([verify(b,5) for b in range(38,41)] + [verify(b,7) for b in range(41,50)],indent=2))

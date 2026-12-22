"""Check the four remaining pentagon counts at order 44."""

from hashlib import sha256
import json
from pathlib import Path
from runpy import run_path


PREVIOUS = run_path(str(Path(__file__).with_name('verifier-c13-pentagones44.py')))


def verify():
    order = 44
    required = PREVIOUS['BUDGET'](order)
    ceilings = {}
    boundary = []
    for count in range(3, 7):
        residual = order - 5 * count
        outside = PREVIOUS['CYCLE_BUDGET']((5,) * count)
        ceiling = 0
        for a in range(max(0, residual - 20), residual // 2 + 1):
            b = residual - a
            max_defects = a * b + outside + 2 * residual * count - required
            if max_defects < 0:
                continue
            for p in range(a + 1):
                for q in range(b + 1):
                    left = p * max(0, (b - 4) // 2 + 1)
                    right = q * max(0, (a - 4) // 2 + 1)
                    defects = max(left, right, left + right - p * q)
                    if defects > max_defects:
                        continue
                    cut = 2 * residual
                    for good in (a - p, b - q):
                        if good >= 5:
                            cut -= good - 1
                    bound = a * b - defects + outside + count * cut
                    if bound >= required:
                        if count == 5:
                            assert (a, b, p, q, defects, max_defects) == (9, 10, 5, 6, 20, 20)
                            # The four good vertices on the left see all ten opposite
                            # vertices. Use any fifth left vertex as an internal vertex.
                            assert a - p == 4 and left == max_defects and b - left // p >= 4
                            gain = count * (a - p - 1)
                        else:
                            assert count == 6 and (a, b) == (7, 7) and max_defects <= 8
                            # Among the five vertices with fewest defects, each misses
                            # at most two neighbours and at least one misses at most one.
                            assert max_defects < min(3 * (a - 4), 2 * a)
                            assert b - 2 - 2 >= 3 and b - 1 - 2 >= 4
                            gain = count
                        boundary.append(dict(count=count, sides=[a,b], low=[p,q],
                                             defects=defects, original=bound, gain=gain))
                        bound -= gain
                    ceiling = max(ceiling, bound)
        assert ceiling < required, (count, ceiling, required)
        ceilings[count] = ceiling
    return dict(order=order, required=required, ceilings=ceilings, boundary=boundary)


if __name__ == '__main__':
    print(json.dumps(dict(authored_by='EPISTEME',
                          source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          verified=verify()), indent=2))

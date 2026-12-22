"""Check clique K11 and pentagon-cut budgets without enumerating graphs."""

from hashlib import sha256
import json
from math import comb
from pathlib import Path
from runpy import run_path

SOURCE = Path(__file__).with_name('verifier-c13-mailles3-5.py')
PREVIOUS = run_path(str(SOURCE))


def budget(block_order):
    return 392 - comb(50 - block_order, 2)


def clique_eleven():
    # After the shortest exterior path, at most 27 light vertices remain.
    assert all(PREVIOUS['edge_cap'](size) <= 7 * size for size in range(28))
    result = []
    for order in range(38, 50):
        ceiling = 11 * (order - 11) - 27
        assert ceiling < budget(order)
        result.append(dict(order=order, ceiling=ceiling, required=budget(order)))
    return result


def one_pentagon(order):
    rest = order - 5
    required = budget(order)
    profiles = []
    for a in range(rest - 20, rest // 2 + 1):
        b = rest - a
        defects = a * b - (required - 5 - 2 * rest)
        if defects < 0:
            continue
        # In the bipartite remainder, choose paths with high-degree ends.
        left_loss, right_loss = min((b - 5) // 2, 6), min((a - 5) // 2, 6)
        assert min(a - defects // (left_loss + 1), b - defects // (right_loss + 1)) >= 6
        for p in range(max(0, a - 18), a + 1):
            for q in range(max(0, b - 18), b + 1):
                left, right = p * (b - 7), q * (a - 7)
                incident = max(left, right, left + right - p * q)
                if incident > defects:
                    continue
                good_left, good_right = a - p, b - q
                left_cut = max(good_left, 2 if good_left else 0)
                right_cut = max(good_right, 2 if good_right else 0)
                base = 5 + a * b - incident + 2 * (p + q)
                ceiling = base + left_cut + right_cut
                if ceiling < required:
                    continue
                one_retained_side = base + max(left_cut, right_cut)
                exceptional = one_retained_side >= required
                if exceptional:
                    assert (order, a, b, p, q) == (45, 20, 20, 2, 2)
                    assert one_retained_side - required == 1 and base < required
                missing = ceiling - required
                assert min(good_left, good_right) >= 17
                assert min(8 - p, 8 - q) >= 5 and missing <= 19
                profiles.append(dict(left=a, right=b, low_left=p, low_right=q,
                                     defects_between_retained=missing, one_retained_side=exceptional))
    return dict(order=order, profiles=profiles)


if __name__ == '__main__':
    print(json.dumps(dict(authored_by='EPISTEME',
                          source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          clique_eleven=clique_eleven(),
                          one_pentagon=[one_pentagon(order) for order in range(43, 50)]),
                     indent=2))

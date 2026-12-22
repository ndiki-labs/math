"""Check the edge margin that forces a long ear for clique orders three to five."""

import json
from math import comb


def verify(clique):
    rows = []
    for order in range(38, 50):
        rest = order - clique
        floor = 392 - comb(50 - order, 2)
        ceiling = comb(clique, 2) + (clique - 1) * rest + (13 - clique) * (rest - 1) // 2
        assert ceiling < floor
        rows.append(dict(order=order, floor=floor, ceiling=ceiling, margin=floor - ceiling))
    return dict(clique=clique, rows=rows, minimum_margin=min(row['margin'] for row in rows))


if __name__ == '__main__':
    print(json.dumps(dict(authored_by='EPISTEME', comparisons=[verify(clique) for clique in (3, 4, 5)]), indent=2))

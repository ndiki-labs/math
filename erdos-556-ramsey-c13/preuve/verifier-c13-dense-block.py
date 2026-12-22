"""Rejoue les budgets d'entiers de C13-DENSE-BLOCK.md."""
from math import comb
import json


def extremal(order):
    if order <= 12:
        return comb(order, 2)
    if order <= 21:
        return 66 + comb(order - 11, 2)
    return order * order // 4


def brandt(order):
    return (order - 1) ** 2 // 4 + 1


def kopylov(order, length):
    return max(
        comb(length - size, 2) + size * (order - length + size)
        for size in (2, (length - 1) // 2)
    )


def block_cap(order):
    if order <= 12:
        return extremal(order)
    return min(extremal(order), max(order * order // 4, brandt(order), kopylov(order, 13)))


def budget(cost, max_order, *, omit=()):
    prices = [
        (order - 1, block_cap(order))
        for order in range(2, min(max_order, cost + 1) + 1)
        if order not in omit
    ]
    table = [0]
    for available in range(1, cost + 1):
        table.append(max(
            [table[-1]]
            + [count + table[available - price] for price, count in prices if price <= available]
        ))
    return table[cost]


def certificate():
    need = (comb(49, 2) + 2) // 3
    cap35 = budget(48, 35)
    assert (need, cap35) == (392, 378)

    rows = []
    for order in range(36, 50):
        outside_cap = budget(49 - order, 49)
        block_min = need - outside_cap
        circumference_min = max(
            length for length in range(13, order + 1) if block_min > kopylov(order, length)
        )
        high_odd_girth_cap = 2 * order - 15 + extremal(order - 15)
        assert high_odd_girth_cap < block_min
        bipartitions = [
            (small, order - small)
            for small in range(1, order // 2 + 1)
            if order - small <= 20 and small * (order - small) >= block_min
        ]
        rows.append(dict(order=order, block_min=block_min, outside_cap=outside_cap,
                         circumference_min=circumference_min, brandt_cap=brandt(order),
                         short_circumference_cap=kopylov(order, 13),
                         high_odd_girth_cap=high_odd_girth_cap, bipartitions=bipartitions))

    b36, b37, _, b39, b40, *_ = rows
    assert all(kopylov(row["order"], 13) < row["block_min"] for row in rows)
    assert b36["block_min"] > b36["brandt_cap"]
    assert b36["bipartitions"] == [(17, 19), (18, 18)]
    assert b37["block_min"] == b37["brandt_cap"]
    assert b39["bipartitions"] == [(19, 20)]
    assert b40["bipartitions"] == [(20, 20)]
    assert all(not row["bipartitions"] for row in rows[5:])

    omit12_at36 = budget(13, 14, omit=(12,))
    omit12_at37 = budget(12, 13, omit=(12,))
    assert (omit12_at36, omit12_at37) == (63, 59)
    assert (need - 18 * 18, need - brandt(37)) == (68, 67)
    assert (comb(12, 2) + comb(3, 2), comb(12, 2) + 2) == (69, 68)
    assert comb(12, 2) + 1 == 67
    assert comb(11, 2) == 55

    witness = dict(order=36 + 11 + 2, edges=18 * 18 - 1 + comb(12, 2) + comb(3, 2),
                   independence_number=18 + 1 + 1)
    assert witness == {"order": 49, "edges": need, "independence_number": 20}
    return dict(needed=need, max_order_at_most_35_cap=cap35, rows=rows,
                without_order_12_at_36_cap=omit12_at36, without_order_12_at_37_cap=omit12_at37,
                one_colour_witness=witness)


if __name__ == "__main__":
    print(json.dumps(certificate(), ensure_ascii=False, sort_keys=True, indent=2))

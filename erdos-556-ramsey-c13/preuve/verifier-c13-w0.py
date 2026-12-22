"""Rejoue les seuils du couplage des attaches de W0."""
import json


def certificate():
    witness_count = 11
    minimum_side_total = 35
    larger_type_minimum = (minimum_side_total + 1) // 2
    between_witnesses = 6
    internal_connectors = 5
    assert 2 + 2 * internal_connectors == 12
    thresholds = [
        dict(s=small, q=defects, t=max(2 * defects + 7,
            13 - small + (between_witnesses * defects) // 5 + small * defects))
        for defects in range(3) for small in range(2, 6)
    ]
    assert [row["t"] for row in thresholds if row["q"] == 1] == [14] * 4
    assert [row["t"] for row in thresholds if row["q"] == 2] == [17, 18, 19, 20]
    for row in thresholds:
        s, q, t = row["s"], row["q"], row["t"]
        assert witness_count - s >= between_witnesses
        assert t - 2 * q - 2 >= internal_connectors
        assert t - (6 * q) // 5 - s * q >= 13 - s >= s
        assert 2 * s + (13 - 2 * s) == 13
    assert larger_type_minimum == 18
    return dict(witness_count=witness_count, internal_connectors=internal_connectors,
                larger_type_minimum=larger_type_minimum, thresholds=thresholds)


if __name__ == "__main__":
    print(json.dumps(certificate(), ensure_ascii=False, sort_keys=True, indent=2))

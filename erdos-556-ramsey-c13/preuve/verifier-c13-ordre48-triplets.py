"""Check the fixed path-window cover and the remaining order-48 budgets."""

from hashlib import sha256
import json
from pathlib import Path
from runpy import run_path


PRIOR = run_path(str(Path(__file__).with_name('verifier-c13-ordre48-deux-pentagones.py')))


def verify():
    path_order = 24
    path_pairs = 11
    blocks = [(start + i, start + i + 4, start + i + 8)
              for start in (0, 12) for i in range(4)]
    assert sorted(pos for block in blocks for pos in block) == list(range(path_order))
    triples = [[(layer, first), (1 - layer, mid), (layer, last)]
               for first, mid, last in blocks for layer in (0, 1)]
    assert all(triple[2][1] - triple[0][1] == 8
               and triple[1][1] - triple[0][1] == triple[2][1] - triple[1][1] == 4
               for triple in triples)
    assert path_order == 2 * path_pairs + 2
    single_cut_pairs = [(i, i + 8) for i in range(8)]
    assert len({pos for pair in single_cut_pairs for pos in pair}) == 16
    multiple_cut_loss = 2 * path_order - len(triples)
    single_cut_loss = 2 * len(single_cut_pairs)
    verified = []
    for row in PRIOR['verify']()['remaining']:
        a, b = row['sides']
        assert path_pairs < a <= b <= 2 * path_pairs
        edges = a * b - row['defects']
        assert edges > path_pairs * b
        cut = row['cut_ceiling']
        assert cut in (1, 10)
        loss = single_cut_loss if cut == 1 else multiple_cut_loss
        ceiling = edges + 10 + cut + 4 * (a + b) - loss
        assert ceiling < 391
        verified.append(dict(row, remainder_edges=edges, attachment_loss=loss, revised_ceiling=ceiling))
    return dict(path_order=path_order, closed=len(verified), remaining=0,
                ceiling=max(row['revised_ceiling'] for row in verified),
                single_cut_ceiling=max(row['revised_ceiling'] for row in verified if row['cut_ceiling'] == 1),
                triples=triples, profiles=verified)


if __name__ == '__main__':
    print(json.dumps(dict(authored_by='EPISTEME', source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          verified=verify()), indent=2))

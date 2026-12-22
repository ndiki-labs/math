"""Check the seven order-49 rows under the four-pentagon cut bound."""

import json
from pathlib import Path
from runpy import run_path


PRIOR = run_path(str(Path(__file__).with_name('verifier-c13-49-quatre-positions.py')))


def verify():
    counts = PRIOR['verify']()
    excluded, kept = [], []
    for row in counts['survivors']:
        cycles = tuple(row['cycles'])
        if len(cycles) != 4:
            kept.append(row)
            continue
        a, b = row['sides']
        defects = row['defects']
        remainder_edges = a*b-defects
        path = PRIOR['PREVIOUS']['path_order'](a,b,defects)
        windows = PRIOR['PREVIOUS']['W']
        counts_for_path = tuple(windows['window_counts'](group,path)
                                for group in windows['groups'](path))
        loss_balanced = max(8*triples+4*(short+long)
                            for triples,short,long in counts_for_path)
        loss_deficient = 4*max(triples+long for triples,_,long in counts_for_path)
        assert loss_balanced>=36 and loss_deficient>=32
        joint = max(33-loss_balanced,29-loss_deficient)
        ceiling = remainder_edges+20+2*(a+b)*4+joint
        excluded.append(dict(row,ceiling=ceiling))
    assert len(excluded)==7 and len(kept)==148
    assert max(row['ceiling'] for row in excluded)==391
    return dict(authored_by='EPISTEME', order=counts['order'], required=counts['required'],
                pentagon_cut_ceiling=33, prior_profiles=counts['remaining_profiles'],
                excluded=len(excluded), excluded_ceiling=max(row['ceiling'] for row in excluded),
                remaining_profiles=len(kept), exclusions=excluded, survivors=kept)


if __name__=='__main__':
    print(json.dumps(verify(),indent=2))

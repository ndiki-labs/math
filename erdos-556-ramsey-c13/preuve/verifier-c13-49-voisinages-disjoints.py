"""Audit all 22 order-49 pairs left by the two-pentagon argument."""

from collections import Counter
import json
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
PRIOR = run_path(str(ROOT/'verifier-c13-49-coupes-extremes.py'))


def verify():
    prior = PRIOR['verify']()
    source = PRIOR['PRIOR']['PRIOR']['PREVIOUS']
    source['check_core_paths']()
    ancestors = source['verify']()
    budgets = {row['defects']:row['cap_by_cut'] for row in ancestors['budgets']}
    old_rows = {row['defects']:row['ceiling'] for row in ancestors['survivors']
                if tuple(row['cycles'])==(5,5)}
    a,b = 19,20
    exclusions, residual = [],[]
    cuts = Counter()
    for profile in prior['residual']:
        defects = profile['defects']
        for cut in profile['cuts']:
            cuts[cut] += 1
            inside = a*b-defects+10+cut
            old = min(old_rows[defects],budgets[defects][cut],
                      inside+PRIOR['coupled_cap'](a,b,defects,cut))
            assert old>=prior['required']
            if cut==1:
                residual.append(dict(defects=defects,cut=cut,ceiling=old,
                                     extra_attachments_needed=prior['required']-inside-2*(a+b)))
                continue
            assert cut in (9,10)
            multiple_a = min(a,1+defects//b)
            multiple_b = min(b,1+defects//a)
            attachments = a+b+3*(multiple_a+multiple_b)
            ceiling = min(old,inside+attachments)
            assert ceiling<prior['required']
            exclusions.append(dict(defects=defects,cut=cut,ceiling=ceiling,
                                   max_multiple=[multiple_a,multiple_b],attachments=attachments))
    assert len(exclusions)==14 and len(residual)==8 and sum(cuts.values())==22
    return dict(authored_by='EPISTEME',order=49,required=prior['required'],prior_pairs=sum(cuts.values()),
                prior_profiles=prior['remaining_profiles'],tested_by_cut=dict(cuts),
                excluded_pairs=len(exclusions),excluded_ceiling=max(row['ceiling'] for row in exclusions),
                remaining_pairs=len(residual),remaining_profiles=len(residual),exclusions=exclusions,residual=residual)


if __name__=='__main__':
    print(json.dumps(verify(),indent=2))

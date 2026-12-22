"""Recheck the remaining girth-five rows using prescribed bipartite paths."""

import json
from pathlib import Path
from runpy import run_path


PRIOR = run_path(str(Path(__file__).with_name('verifier-c13-ordre48-suites.py')))


def good_vertices(side, opposite, missing):
    assert side >= 5
    internal_defect = missing // (side - 4)
    assert opposite - 2 * internal_defect >= 4
    low_degree_defect = opposite - internal_defect - 1
    assert low_degree_defect > 0
    return side - missing // low_degree_defect


def verify():
    prior = PRIOR['verify']()
    groups = []
    for group in prior['residual']:
        pentagons = len(group['cycles'])
        assert group['cycles'] == (5,) * pentagons
        cut_budget = PRIOR['CUTS']['cycle_budget'](group['cycles'])
        rows = []
        for prior_row in group['rows']:
            left, right = prior_row['sides']
            missing = prior_row['defects']
            good_left = good_vertices(left, right, missing)
            good_right = good_vertices(right, left, missing)
            assert min(good_left, good_right) >= 1
            saved = pentagons * (good_left + good_right - 2)
            edges = prior_row['edges']
            assert edges == left * right - missing
            ceiling = edges + cut_budget + 2 * pentagons * (left + right) - saved
            assert ceiling < prior['required']
            rows.append(dict(sides=[left, right], missing=missing,
                             good_vertices=[good_left, good_right], ceiling=ceiling))
        groups.append(dict(pentagons=pentagons, ceiling=max(row['ceiling'] for row in rows),
                           rows=rows))
    assert [(len(group['rows']), group['ceiling']) for group in groups] == [(32, 384), (2, 363)]
    return dict(authored_by='EPISTEME', required=prior['required'], groups=groups)


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))

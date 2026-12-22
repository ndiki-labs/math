# SPDX-FileCopyrightText: 2026 Christian Hissibini
# SPDX-License-Identifier: MIT
"""Check the arithmetic reduction, conditional on the identified external results."""
from pathlib import Path
from math import comb
import json,sys
if sys.flags.optimize:raise SystemExit('Use Python without -O.')
d=json.loads(Path(__file__).with_name('SOURCES.json').read_text())
rows=[]
for r in d['published_cycle_values']['rows']:
 n=r['n'];v=r['ramsey_number'];assert n in (4,6,8) and v<=4*n-3
 rows.append(dict(n=n,upper_bound=v,master_target=4*n-3))
r=d['c10_extremal_value']['row'];assert not r['edge_value_marked_as_lower_bound']
assert (r['vertices'],r['edges'])==(27,111)
assert 3*r['edges']<comb(r['vertices'],2) and 27<=4*10-3
rows.append(dict(n=10,upper_bound=27,master_target=37))
print(json.dumps(dict(status='PASS',scope='Arithmetic conditional on cited external results',rows=rows,c10_colour_edge_cap=333,c10_complete_edges=351,external_proofs_replayed=False),indent=2))

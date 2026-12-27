"""Compare support DP to the frozen exhaustive sweep, and price dependencies."""
import csv, io, json, sys
from support import solve, BASE
data=json.loads((BASE/'fixture.json').read_bytes())
out=io.StringIO()
writer=csv.writer(out,lineterminator='\n')
writer.writerow(('cap','flat','closed','loss','flat_states','closed_states'))
with (BASE/'curve.csv').open() as tab:
    for row in csv.DictReader(tab):
        b=int(row['cap'])
        flat,closed=[solve(data,b,4,c) for c in (False,True)]
        u,v=flat['bytes_saved'],closed['bytes_saved']
        assert u==int(row['opt4']) and u>=v>=int(row['none'])
        writer.writerow((b,u,v,u-v,flat['final_states'],closed['final_states']))
if (BASE/'closed.csv').exists():
    assert (BASE/'closed.csv').read_text()==out.getvalue()
print(out.getvalue(),end='')

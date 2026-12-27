"""Replay only the extracted macro. Independently verify the transfer fixtures."""
from pathlib import Path
from hashlib import sha256
import json
import argparse
from verify import M, simulate

def main():
    cli = argparse.ArgumentParser()
    cli.add_argument('--snapshot', type=Path, help='Optional original MCC10 directory')
    src = cli.parse_args().snapshot
    fixture = json.loads(Path(__file__).with_name('specimen.json').read_text())
    flat = {1:(8,),2:(16,),3:(32,),**{4+i:(-i-1,) for i in range(6)}}
    depth = {i:0 for i in flat}
    for t,(a,b) in enumerate(fixture['pairs_through_49'],10):
        flat[t]=flat[a]+flat[b]
        depth[t]=1+max(depth[a],depth[b])
    assert depth[49]==6 and flat[49]==M
    for widths in [(5,)*8,(7,3)*4]:
        output, trace=simulate(M,widths)
        # Exercise the inverse bit assignment on all 40 unit vectors.
        basis = [1<<j for j in range(40)]
        for vector in [0, 2**40-1, *basis]:
            words=[0,0]
            field_bits=sum(output,())
            for j,(r,h) in enumerate(field_bits):
                words[r] |= ((vector>>j)&1)<<h
            read=sum(((words[r]>>h)&1)<<j for j,(r,h) in enumerate(field_bits))
            assert read==vector
    if src:
        for f,h in fixture['files'].items():
            assert sha256((src/f).read_bytes()).hexdigest()==h
        def read(f):
            return json.loads((src/f).read_text())
        assert read('isa10.json')['rules'][:40]==fixture['pairs_through_49']
        target=read('reports10/apidocs_discover.json')['options']['event-delta7x3u4o0']['trace'][0]
        assert target==fixture['target']
        tr=[a for a in read('training10.json') if a['p']==target['p']]
        assert len(tr)==9 and all(r['width']==[5]*8 for r in tr)
    assert tuple(sum((flat[i] for i in fixture['target']['p']),()))==M
    assert fixture['target']['seq']==[49] and fixture['target']['width']==[7,3]*4
    print('M49 depth, expansion, source and target round trips passed')
if __name__=='__main__':
    main()

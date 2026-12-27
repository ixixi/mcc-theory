"""Construct all minimal requirements per route and do exact shared-library selection.
An independent implementation, including a model requiring grammar dependencies.
"""
from functools import lru_cache
from pathlib import Path
from itertools import combinations
import json

BASE=Path(__file__).resolve().parent
def members(mask):
    return [i+10 for i in range(mask.bit_length()) if (mask>>i)&1]
def subsets(mask):
    m=mask
    while True:
        yield m
        if m==0: break
        m=(m-1)&mask

def solve(case,cap,k,closed=False):
    # A position DP, with explicit arc masks. A separator has zero price
    # and prevents any phrase matching across a stream boundary.
    exp={i:(i,) for i in range(1,10)}
    req={i:0 for i in exp}
    for i,(a,b) in enumerate(case["rules"],10):
        exp[i]=exp[a]+exp[b]
        req[i]=(1<<(i-10)) | ((req[a]|req[b]) if closed else 0)
    @lru_cache(None)
    def supports(streams):
        seq=tuple(j for stream in streams for j in (0,)+stream)
        costs=[{} for _ in range(len(seq)+1)]
        costs[0][0]=0
        for pos,op in enumerate(seq):
            transitions=([(pos+1,0,0)] if not op else
                         [(pos+len(w),req[t],1) for t,w in exp.items() if seq[pos:pos+len(w)]==w])
            for mask,value in costs[pos].items():
                for end,bits,add in transitions:
                    new=bits|mask
                    if new.bit_count()>k or value+add>cap: continue
                    dst=costs[end]
                    if value+add < dst.get(new,cap+1):
                        dst[new]=value+add
            costs[pos].clear()
        ok=costs[-1]
        return [x for x in ok if not any(y!=x and y in ok for y in subsets(x))]
    tasks=[]
    sizes={}
    for name,obj in case['tasks'].items():
        opts=obj['options']
        best={0:(0,'base')}
        for key,(size,err,_,pairs) in opts.items():
            delta=opts['base'][0]-size
            if delta<=0 or err>obj['eps']:continue
            profiles=tuple(tuple(t[0]) for t in pairs)
            for need in supports(profiles):
                best[need]=max(best.get(need,(0,'')),(delta,key))
        # Drop a requirement if a strict subset delivers at least its saving.
        best={m:v for m,v in best.items() if not any(x!=m and x in best and best[x][0]>=v[0] for x in subsets(m))}
        if len(best)>1 or best[0][0]:
            tasks.append((name,best))
            sizes[name]=[len(best),max(m.bit_count() for m in best)]
    # Choose one feasible emission per task. Charge a rule just once.
    table={0:(0,())}
    for name,opts in sorted(tasks,key=lambda t:len(t[1])):
        new={}
        for past,(score,history) in table.items():
            for need,(value,key) in opts.items():
                mask=past|need
                if mask.bit_count()<=k and score+value>new.get(mask,(-1,))[0]:
                    new[mask]=(score+value,history+((name,key,value),))
        table=new
    mask=min(table,key=lambda x:(-table[x][0],x.bit_count(),x))
    gain,picks=table[mask]
    return dict(prerequisites=closed,cap=cap,budget=k,bytes_saved=gain,
                names=members(mask),choices=[list(t) for t in picks],
                support_count_and_max_size=sizes,final_states=len(table))

if __name__=='__main__':
    case=json.loads((BASE/'fixture.json').read_bytes())
    out=[solve(case,17,4,closed=c) for c in (False,True)]
    assert out[0]['bytes_saved']==38695
    print(json.dumps(out,indent=2))
    if (BASE/'support.json').exists():
        assert json.loads((BASE/'support.json').read_bytes())==out

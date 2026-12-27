"""Counterfactual dictionary audit. Standard library only. No MCC imports or timers."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
from zipfile import ZipFile
import csv, io, json

ROOT = Path(__file__).resolve().parent
ZSHA = 'd9a65d6a24863176f79c3a2b40ea4580b0d9b47ab99dd35ce2a8c33ae90c09a1'
if not __debug__:
    raise RuntimeError("Use Python without -O; assertions are checks.")


def extract(path):
    assert sha256(path.read_bytes()).hexdigest() == ZSHA
    tasks, src = {}, {}
    with ZipFile(path) as z:
        def load(n):
            raw = z.read('mcc10/'+n+'.json')
            src[n] = sha256(raw).hexdigest()
            return json.loads(raw)
        m = load('manifest10')
        rules = load('standard10')['rules']
        for k in list(m)[:15]:
            r = load('reports10/'+k+'_macros')
            assert r['mode']=='macros' and r['rules']==rules
            assert r['eps']==m[k]['eps'] and r['wsha']==m[k]['wsha']
            assert r['options']['base']['hash']==m[k]['base']
            assert r['options']['base']['bytes']==m[k]['bytes']
            opts = {}
            for name,v in r['options'].items():
                assert v['ok'] and v['err'] <= r['eps']
                opts[name]=[v['bytes'],v['err'],v['hash'],[[t['p'],t['seq']] for t in v['trace']]]
            tasks[k]=dict(eps=r['eps'],compact=r['picks']['compact'],options=opts)
    return dict(archive_sha256=ZSHA,source_sha256=src,rules=rules,tasks=tasks)


def analyze(data):
    ex = {i:str(i) for i in range(1,10)}
    for i,(a,b) in enumerate(data['rules'],10):
        ex[i]=ex[a]+ex[b]
    assert len(ex)==57 and len(data['tasks'])==15
    ids = tuple(range(10,58))
    traces, recorded, n = [], 0, 0
    eligible=defaultdict(list)
    for task,obs in data['tasks'].items():
        base=obs['options']['base'][0]
        for name,(size,err,_,pairs) in obs['options'].items():
            assert err<=obs['eps'] and size>0
            programs=[]
            for primitive,seq in pairs:
                p=''.join(map(str,primitive))
                assert all(i in range(1,10) for i in primitive)
                assert p==''.join(ex[i] for i in seq)
                programs.append(p)
                if name==obs['compact']:
                    traces.append(p)
                    recorded+=len(seq)
            if name not in ('base','dense'):
                n+=1
            if size<base:
                assert name!='dense' and programs
                eligible[task].append((name,base-size,programs))
    assert (n,len(traces),sum(map(len,traces)),recorded)==(80,47,348,74)
    allp={p for opts in eligible.values() for _,_,ps in opts for p in ps}
    matches={p:frozenset(i for i in ids if ex[i] in p) for p in allp|set(traces)}

    @cache
    def shortest(p,subset):
        d=list(range(len(p)+1))
        for j in range(len(p)):
            d[j+1]=min(d[j+1],d[j]+1)
            for i in subset:
                q=ex[i]
                if p.startswith(q,j):
                    k=j+len(q)
                    d[k]=min(d[k],d[j]+1)
        return d[-1]

    def L(p,S):
        return shortest(p,matches[p].intersection(S))

    def U(S):
        return sum(len(p)-L(p,S) for p in traces)

    witness=[(10,),(10,11),(10,21),(10,11,21)]
    assert [ex[i] for i in (10,11,21)]==['44','14','444']
    for S in witness:
        for i in S:
            assert all(j<=9 or j in S for j in data['rules'][i-10])
    gain=[U(S) for S in witness]
    assert gain==[86,98,97,123]
    details={}
    for p,repeat in sorted(Counter(traces).items()):
        a,b,c,d=[L(p,S) for S in witness]
        details[p]=dict(repeat=repeat,lengths=[a,b,c,d],interaction=repeat*(b+c-a-d))
    assert sum(x['interaction'] for x in details.values())==14

    # Every covered gap is counted once per trace irrespective of overlapping hits.
    masks={i:0 for i in ids}
    offset=0
    for p in traces:
        for i in matches[p]:
            for j in range(len(p)):
                if p.startswith(ex[i],j):
                    masks[i] |= ((1<<(len(ex[i])-1))-1)<<(offset+j)
        offset+=len(p)-1

    def coverage(S):
        mask=0
        for i in S:
            mask |= masks[i]
        return mask.bit_count()

    def greedy4(f):
        S=()
        for _ in range(4):
            S+=(max((i for i in ids if i not in S),key=lambda i:f(S+(i,))),)
        return S

    token_active=[i for i in ids if masks[i]]
    opt=max(combinations(token_active,4),key=U)
    # No ties from inactive macros if every <=3 dictionary has strictly lower value.
    best_smaller=max(U(S) for S in combinations(token_active,3))
    assert best_smaller<U(opt)
    joint_ties=[S for S in combinations(token_active,4) if U(S)==U(opt)]
    cov={}
    for name,S in [('all',ids),('coverage_greedy',greedy4(coverage)),('token_greedy',greedy4(U)),('token_opt',opt)]:
        assert U(S)<=coverage(S)<=2*U(S)
        cov[name]=dict(entries=S,gain=U(S),coverage=coverage(S))
    print('Coverage:',cov,flush=True)

    active=sorted(set().union(*(matches[p] for p in allp)))
    assert len(active)==31
    cap=max(sum(map(len,ps)) for opts in eligible.values() for _,_,ps in opts)
    assert cap==46

    def menus(S):
        return {k:[(name,s,sum(L(p,S) for p in ps)) for name,s,ps in opts] for k,opts in eligible.items()}

    def curve(S):
        steps=[0]*(cap+1)
        for opts in menus(S).values():
            best=0
            for _,saving,t in sorted(opts,key=lambda x:x[2]):
                if saving>best:
                    steps[t]+=saving-best
                    best=saving
        for b in range(1,cap+1):
            steps[b]+=steps[b-1]
        return steps

    def picks(S,b):
        return {k:max(((s,n,t) for n,s,t in opts if t<=b),default=(0,'base',0)) for k,opts in menus(S).items()}

    values={S:curve(S) for k in range(5) for S in combinations(active,k)}
    assert len(values)==36457
    full=curve(ids)
    for name,row in cov.items():
        row['cap17_bytes_saved']=curve(row['entries'])[17]
    v17=[curve(S)[17] for S in joint_ties]
    print('Token opt tie:',joint_ties,v17,'greedy',[(k,v['cap17_bytes_saved']) for k,v in cov.items()],flush=True)
    assert len(ids)-len(active)>=4

    def greedy(b):
        reach={()}
        for _ in range(4):
            nxt=set()
            for S in reach:
                scores={T:values[T][b] for i in active if i not in S for T in [tuple(sorted(S+(i,)))]}
                scores[S]=values[S][b]  # consume one inactive slot
                best=max(scores.values())
                nxt.update(T for T,g in scores.items() if g==best)
            reach=nxt
        best=max(values[S][b] for S in reach)
        return min(values[S][b] for S in reach),best,min(S for S in reach if values[S][b]==best)

    output=io.StringIO()
    writer=csv.writer(output,lineterminator='\n')
    writer.writerow(['cap','none','greedy_min','greedy_max','opt4','all48','one_opt_active_set'])
    robust,gap,example=[],[],{}
    for b in range(1,cap+1):
        opt=max(values,key=lambda S:values[S][b])
        val=values[opt][b]
        lo,hi,best_greedy=greedy(b)
        assert values[()][b]<=lo<=hi<=val<=full[b]
        if hi<val:
            robust.append(b)
        if lo<val:
            gap.append(b)
        writer.writerow([b,values[()][b],lo,hi,val,full[b],' '.join(map(str,opt))])
        if b==17:
            assert (lo,hi,val)==(33375,33375,38695)
            example=dict(cap=b,none=picks((),b),optimum_set=opt,optimum=picks(opt,b),
                         token_savings_of_byte_opt=U(opt),token_opt_ties=len(v17),
                         token_opt_bytes_range=[min(v17),max(v17)],best_greedy_active=best_greedy,best_greedy=picks(best_greedy,b))
            assert sum(a[0] for a in example['optimum'].values())==val
    and_case=[values[S][4] for S in [(49,),(27,49),(28,49),(27,28,49)]]
    assert and_case==[19346,19346,19346,25533]
    result=dict(
        fixture_sha256=sha256((ROOT/'fixture.json').read_text(encoding='utf8').encode()).hexdigest(),
        compact=dict(programs=len(traces),primitives=sum(map(len,traces)),recorded=recorded,
                     optimal_all48=348-U(ids),closed_sets=witness,total_gain=gain,
                     by_program=details,coverage=cov),
        portfolio=dict(tasks=len(data['tasks']),candidates=n,
                       smaller_count=sum(map(len,eligible.values())),smaller_tasks=len(eligible),
                       improving_programs_unique=len(allp),active=active,
                       equivalent_library_count=sum(comb(48,i) for i in range(5)),
                       distinct_active_subsets=len(values),all_greedy_ties_lose=robust,
                       some_greedy_tie_loses=gap,cap4_interaction=and_case,cap17=example))
    return result,output.getvalue()


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--archive',type=Path,help='re-extract and check from original ZIP')
    ap.add_argument('--write',action='store_true',help='write expected results (also fixture if --archive)')
    args=ap.parse_args()
    source=ROOT/'fixture.json'
    if args.archive:
        archived=extract(args.archive)
        if args.write:
            source.write_bytes((json.dumps(archived,separators=(',',':'))+'\n').encode())
        else:
            assert archived==json.loads(source.read_bytes())
    result,rows=analyze(json.loads(source.read_bytes()))
    for name,text in [('results.json',json.dumps(result,indent=2)+'\n'),('curve.csv',rows)]:
        if args.write:
            (ROOT/name).write_bytes(text.encode())
        else:
            assert (ROOT/name).read_text(encoding='utf8')==text,name
    print('Compact gain:',result['compact']['total_gain'])
    print('All greedy ties lose at caps:',result['portfolio']['all_greedy_ties_lose'])
    print('Offline parsing and portfolio audit passed.')

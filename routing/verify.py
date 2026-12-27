#!/usr/bin/env python3
"""Independent exact checks for the transfer paper, standard Python 3.10+.
This is a bounded model checker, not a formal proof of the general results.
"""
from collections import Counter
from itertools import product, combinations
from math import comb
from pathlib import Path
import json
import sys

M = (32, -1, 8, -2, -1, -1, -1, -2, -1, -1, -1)
# Positive = read the given number of bits. -(j+1) = take from 0-based slot j.


def simulate(program, widths, limit=6):
    """Literal bit-index simulation. Distinct physical bits serve as symbols."""
    words, touched, slots = [], set(), []
    fields, current, trace = [], [], []
    for op in program:
        if len(fields) == len(widths):
            return None
        if op > 0:
            if len(slots) == limit:
                return None
            slots.append(len(words))
            words.append(list(range(op)))
            continue
        j = -op-1
        if not (0 <= j < len(slots)):
            return None
        r = slots[j]
        touched.add(r)
        while words[r] and len(current) < widths[len(fields)]:
            current.append((r, words[r].pop(0)))
        done = len(current) == widths[len(fields)]
        trace.append((r, len(fields), done, not words[r]))
        if done:
            fields.append(tuple(current))
            current = []
        if not words[r]:
            del slots[j]
    if len(fields) != len(widths) or len(touched) != len(words):
        return None
    flat = sum(fields, ())
    assert len(flat) == len(set(flat)) == sum(widths)
    return tuple(fields), tuple(trace)


def enumerator(program, d, U, limit=6, full=False):
    """Width-count DP. Also return an upper diagnostic on layer size."""
    if not program or program[-1] >= 0:
        return 0, 0
    # (closed fields, open width, ((capacity left, touched), ...))
    states = Counter({(0, 0, ()): 1})
    peak = 1
    for op in program:
        nxt = Counter()
        for (f, z, slots), mass in states.items():
            if f == d:
                continue
            if op > 0:
                if len(slots) < limit:
                    nxt[f, z, slots+((op, False),)] += mass
                continue
            j = -op-1
            if not (0 <= j < len(slots)):
                continue
            a = slots[j][0]
            for t in range(1, min(a, U-z)+1):
                rem = () if t == a else ((a-t, True),)
                new = slots[:j]+rem+slots[j+1:]
                nxt[f+1, 0, new] += mass
                if a == t and z+t < U:
                    nxt[f, z+t, new] += mass
        states = nxt
        peak = max(peak, len(nxt))
    n = sum(mass for (f,z,s),mass in states.items() if f == d and z == 0
            and all(used for _,used in s) and (not full or not s))
    return n, peak


def chamber_count(trace, capacities):
    """Uncapped product formula for one feasible trace."""
    result = 1
    for r, cap in enumerate(capacities):
        row = [edge for edge in trace if edge[0] == r]
        result *= comb(cap-1, len(row)-int(row[-1][-1]))
    return result


def test_forest(trace, fields, words):
    parent = list(range(fields+words))
    def root(i):
        while i != parent[i]:
            i = parent[i]
        return i
    for r,i,_,_ in trace:
        x,y = root(fields+r),root(i)
        assert x != y
        parent[x] = y
    marks = Counter(root(i) for _,i,f,e in trace if f and e)
    used_up = {r for r,_,_,e in trace if e}
    for r in range(words):
        if r not in used_up:
            marks[root(fields+r)] += 1
    assert marks == Counter(set(map(root,range(fields+words))))


def check_small():
    counts = Counter()
    # Every valid complete schedule has a final take.
    for length in range(2, 7):
        for q in product([2,3,-1,-2], repeat=length-1):
            for op in (-1,-2):
                p = q+(op,)
                caps = tuple(a for a in p if a>0)
                if not 1 <= len(caps) <= length//2:
                    continue
                W = sum(caps)
                for d in range(1,min(3,length-len(caps))+1):
                    counts['queries'] += 1
                    hist = Counter()
                    capped = full = 0
                    for total in range(d,W+1):
                        for div in combinations(range(1,total), d-1):
                            boundaries = (0,)+div+(total,)
                            w = tuple(b-a for a,b in zip(boundaries,boundaries[1:]))
                            counts['schemas_tested'] += 1
                            result = simulate(p,w,2)
                            if result is None:
                                continue
                            _, trace = result
                            test_forest(trace,d,len(caps))
                            hist[trace] += 1
                            counts['accepted'] += 1
                            capped += int(max(w)<=3)
                            full += int(total==W)
                    counts['traces'] += len(hist)
                    for t,n in hist.items():
                        assert n == chamber_count(t,caps), (p,d,t,n)
                    assert sum(hist.values()) == enumerator(p,d,W,2)[0]
                    assert capped == enumerator(p,d,3,2)[0]
                    assert full == enumerator(p,d,W,2,True)[0]
    return dict(counts)


def common(profiles, allowed=(8,16,32), R=1, budget=200000, full=False):
    """BFS for a *shortest primitive-count* common program, with a state guard."""
    from collections import deque
    initial = tuple((0,0,()) for _ in profiles)
    seen = {initial}
    q = deque([(initial,())])
    while q:
        s,p = q.popleft()
        if all(i==len(w) and (not full or not slots) and all(b for _,b in slots)
               for w,(i,z,slots) in zip(profiles,s)):
            return p, len(seen)
        for op in (*allowed, *range(-1,-R-1,-1)):
            nxt = []
            for w,(i,z,slots) in zip(profiles,s):
                if i==len(w):
                    break
                if op>0:
                    if len(slots)==R:
                        break
                    slots = slots+((op,False),)
                else:
                    j = -op-1
                    if j >= len(slots):
                        break
                    cap = slots[j][0]
                    t = min(cap,w[i]-z)
                    slots = slots[:j]+(((cap-t,True),) if cap>t else ())+slots[j+1:]
                    z += t
                    if z==w[i]:
                        i, z = i+1,0
                nxt.append((i,z,slots))
            else:
                ns = tuple(nxt)
                if ns not in seen:
                    seen.add(ns)
                    if len(seen)>budget:
                        raise RuntimeError("BFS guard reached")
                    q.append((ns,p+(op,)))
    return None, len(seen)


def results():
    fam = [a for a in range(1,10) if simulate(M,(a,10-a)*4)]
    assert fam == [3,4,5,7,8,9]
    ck = check_small()
    compatible, peak = enumerator(M,8,32,full=True)
    formula = [comb(31,s-1)*comb(7,8-s)-1 for s in (7,5,6)]
    assert sum(formula) == compatible == 9823370
    assert comb(39,7)-8 == 15380929
    partial = enumerator(M,8,32)[0]
    points = [(5,)*8,(7,3)*4]
    assert simulate(M,points[0])[1] != simulate(M,points[1])[1]
    for m in range(1,9):
        # Test the two endpoint choices, plus all placements of one middle block.
        for w in product(points, repeat=m):
            assert simulate(M*m,sum(w,()))
        for j in range(m):
            assert simulate(M*m,points[0]*j+(6,4)*4+points[1]*(m-1-j)) is None
    program, visited = common(points, R=2)
    assert len(program)==10 and all(simulate(program,w,2) for w in points)
    tight,n = common(points,R=2,full=True)
    assert len(tight)==11 and all(simulate(tight,w,2) for w in points)
    assert common([(1,1),(2,)], allowed=(2,), R=2)[0] is None
    return dict(small=ck, M49=dict(full_by_case=formula,full=compatible,
                 universe=comb(39,7)-8,allow_padding=partial,peak_states=peak,
                 alternating=fam), common_example=dict(first_shortest=program,seen=visited, shortest_tight=tight, tight_seen=n))


if __name__=='__main__':
    got = json.dumps(results(), indent=2, sort_keys=True)+'\n'
    if '--check' in sys.argv:
        assert got == Path(__file__).with_name('expected.json').read_text()
    print(got,end='')

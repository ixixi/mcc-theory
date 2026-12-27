"""Reference certificate for small problems, exact rational arithmetic.
Each tile menu maps a mode ID to (nonnegative cost, nonnegative distortion).
Mode 0 is free of setup charges. Supply a nonnegative charge for each other mode.
"""
from fractions import Fraction as Q
from itertools import combinations,product
from random import Random

def mask_solver(rows,D,fixed):
    if any(not row for row in rows):return
    prices={Q(0)}
    for row in rows:
        for (c,d),(v,e) in combinations(row.values(),2):
            if d!=e and (x:=Q(v-c,d-e))>=0:prices.add(x)
    for t in sorted(prices):
        high=[];low=[];bound=fixed-t*D
        for row in rows:
            val={j:c+t*d for j,(c,d) in row.items()}
            best=min(val.values());bound+=best
            choices=sorted((row[j][1],j) for j,x in val.items() if x==best)
            high.append(choices[-1][1]);low.append(choices[0][1])
        def distortion(a):return sum(r[j][1] for r,j in zip(rows,a))
        if distortion(low)>D:continue
        out=high[:];last=Q(0)
        for i,r in enumerate(rows):
            if distortion(out)<=D:break
            last=r[low[i]][0]-r[high[i]][0];out[i]=low[i]
        cost=fixed+sum(row[j][0] for row,j in zip(rows,out))
        assert distortion(out)<=D and bound<=cost<=bound+last
        return bound,cost,last,tuple(out),t
def certify(rows,D,fees,H=0):
    modes=sorted(fees);sol=[]
    assert 0 not in modes and all(f>=0 for f in fees.values())
    assert all(set(row).issubset(set(modes)|{0}) for row in rows)
    for mask in product((0,1),repeat=len(modes)):
        S={j for j,t in zip(modes,mask) if t}
        r=[{j:e for j,e in row.items() if j==0 or j in S} for row in rows]
        a=mask_solver(r,D,H+sum(fees[j] for j in S))
        if a:sol.append(a)
    if not sol:return None
    lo,_,gap,_,_=min(sol);_,hi,_,order,_=min(sol,key=lambda a:a[1])
    assert hi-lo<=gap
    return lo,hi,order,gap
def check():
    rng=Random(123)
    for _ in range(400):
        rows=[{j:(rng.randrange(9),rng.randrange(16)) for j in range(4)}
              for i in range(rng.randrange(1,6))]
        fees={j:rng.randrange(7) for j in (1,2,3)}
        D=Q(rng.randrange(65),2)
        result=certify(rows,D,fees,3)
        def price(a):
            c,d=map(sum,zip(*(r[j] for r,j in zip(rows,a))))
            return (3+c+sum(fees.get(j,0) for j in set(a))) if d<=D else None
        opt=min((x for a in product(*rows) if (x:=price(a)) is not None),default=None)
        if opt is None:assert result is None
        else:
            l,h,a,g=result
            assert l<=opt<=price(a)<=h<=l+g
    for n in range(1,51):
        l,h,a,g=certify([{0:(0,1),1:(1,0)}]*n,n-1,{1:0})
        assert l==h==1
    print("400 exact menu comparisons and 50 tie checks passed")
if __name__=='__main__':check()

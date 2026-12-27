"""Independent finite checks. Only standard library. No benchmark claims."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
# For every individual family of intervals in these small universes,
# compare recursive disjoint packing with union size, including all overlaps.
def gaps():
    count=0
    for n in range(1,7):
        pairs=list(combinations(range(n),2))
        for bits in range(1<<len(pairs)):
            arcs=[p for i,p in enumerate(pairs) if bits>>i&1]
            dp=[0]*(n+1)
            union=set()
            for j in range(n):
                dp[j+1]=dp[j]
                for l,r in arcs:
                    if r==j:
                        dp[j+1]=max(dp[j+1],dp[l]+j-l)
                        union.update(range(l,r))
            assert dp[n]<=len(union)<=2*dp[n]
            count+=1
    return count
# Compare the mixed batch to all decoys without floating roots,
# using (1-C(j,r)/C(k,r))^b >= (1-p)^j.
def sharp():
    count=0
    for k in range(1,20):
        for b in range(1,k+1):
            for r in range(1,b+1):
                p=Q(comb(b,r),comb(k,r))
                for j in range(1,b+1):
                    assert (1-Q(comb(j,r),comb(k,r)))**b >= (1-p)**j
                    count+=1
    return count
def universal():
    count=0
    # All normalized monotone gains on three names in {0,1,2,3}.
    for vals in product(range(4),repeat=7):
        f=(0,)+vals
        if any(f[m]>f[m|i] for m in range(8) for i in (1,2,4)):continue
        for m in range(8):
            y=max([0]+[3*(h&m).bit_count()-(3*h.bit_count()-f[h]) for h in range(1,8)])
            assert f[m]==y
            count+=1
    return count
if __name__=='__main__':
    print('Interval families',gaps(),'batch inequalities',sharp(),'menu checks',universal())

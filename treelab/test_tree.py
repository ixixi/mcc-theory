"""Independent tiny finite checks of center optimization and emitted circuits."""
import unittest
from itertools import combinations, product
from random import Random

from tree import Tree, solve


def all_parents(n):
    """All rooted labelled trees by filtering parent functions. Root fixed to 0."""
    for tails in product(range(n), repeat=n-1):
        p = (-1,)+tails
        valid = True
        for i in range(1,n):
            u = i
            for _ in range(n):
                if u == 0:
                    break
                u = p[u]
            if u:
                valid = False
                break
        if valid:
            yield p


def brute(tree, alpha, beta, weights, maxD):
    """No distance labels or greedy error allocation. Enumerate all choices."""
    n = len(tree.parent)
    supports = []
    for v in range(n):
        path = set()
        while v:
            path.add(v)
            v = tree.parent[v]
        supports.append(path)
    best = [[float("inf")]*(maxD+1) for _ in range(n)]
    count = 0
    for k in range(n):
        for S in combinations(range(1,n),k):
            fixed = alpha*k + beta*len(set().union(*(supports[u] for u in S)))
            d = [min(len(supports[v]^supports[u]) for u in (0,)+S) for v in tree.rows]
            for e in product(*(range(min(a,maxD)+1) for a in d)):
                if sum(e)>maxD:
                    continue
                count += 1
                val = fixed + sum(w*(a-j) for w,a,j in zip(weights,d,e))
                best[k][sum(e)] = min(best[k][sum(e)], val)
    for k in range(n):
        for b in range(maxD+1):
            if k:
                best[k][b] = min(best[k][b], best[k-1][b])
            if b:
                best[k][b] = min(best[k][b], best[k][b-1])
    return best, count


class TestTree(unittest.TestCase):
    def validate(self, tree, s, D, alpha, beta, w, optimal):
        plan = solve(tree,s,D,alpha,beta,w)
        self.assertEqual(plan.cost, optimal, (tree,s,D,alpha,beta,w))
        self.assertLessEqual(len(plan.centers),s)
        self.assertLessEqual(sum(plan.errors),D)
        self.assertEqual(alpha*len(plan.centers) + beta*len(plan.prelude)
                         + sum(a*b for a,b in zip(plan.private,w)), optimal)
        self.assertTrue(set(plan.centers).issubset(plan.prelude))
        self.assertTrue(all(r.source in (0,)+plan.centers for r in plan.routes))
        A, B = tree.matrix(), plan.matrix()
        self.assertTrue(all(a in (0,1) for row in B for a in row))
        e = tuple(sum((a-b)**2 for a,b in zip(x,y)) for x,y in zip(A,B))
        self.assertEqual(e, plan.errors)
        return plan

    def test_all_small_trees(self):
        rng = Random(20261227)
        total, brute_count = 0, 0
        for n in range(1,6):
            trees = 0
            for p in all_parents(n):
                trees += 1
                for rows in (tuple(range(n)), tuple(rng.randrange(n) for _ in range(4))):
                    alpha, beta = rng.randrange(5), rng.randrange(5)
                    w = tuple(rng.randrange(10) for _ in rows)
                    t = Tree(p, rows)
                    self.assertEqual(Tree.from_matrix(t.matrix()).matrix(), t.matrix())
                    best, count = brute(t,alpha,beta,w,3)
                    brute_count += count
                    for s in range(n):
                        for D in range(4):
                            self.validate(t,s,D,alpha,beta,w,best[s][D])
                            total += 1
            self.assertEqual(trees, 1 if n==1 else n**(n-2))
        print(f"146 rooted labelled trees, {total} DP optima, {brute_count} feasible subset/allocation combinations")

    def test_larger_random(self):
        rng = Random(813)
        count = 0
        for _ in range(50):
            n = rng.randrange(6,10)
            p = (-1,)+tuple(rng.randrange(v) for v in range(1,n))
            permutation = list(range(n))
            rng.shuffle(permutation)
            t = Tree(p, tuple(rng.randrange(n) for _ in range(5)), permutation)
            alpha, beta = rng.randrange(4), rng.randrange(5)
            w = tuple(rng.randrange(7) for _ in t.rows)
            D = rng.randrange(5)
            s = rng.randrange(n)
            best, nc = brute(t,alpha,beta,w,D)
            count += nc
            self.validate(t,s,D,alpha,beta,w,best[s][D])
        print(f"50 additional DP optima, {count} feasible subset/allocation combinations")

    def test_subtraction(self):
        t = Tree((-1,0,1,2,3),(4,3,2,0))
        plan = self.validate(t,1,1,1,1,(100,3,5,1),9)
        self.assertEqual(plan.centers,(3,))
        self.assertEqual(plan.routes[2].steps,(-3,))
        self.assertEqual(plan.evaluate((2,3,5,7,11)),(17,17,10,2))

    def test_boundaries(self):
        self.validate(Tree((-1,),()),20,500,1,1,(),0)
        self.validate(Tree((-1,0,1),(2,2)),0,2**50,0,0,(2**70,1),0)
        self.validate(Tree((-1,0,1),(2,2)),0,1,0,0,(2**70,1),2**70+2)
        a = ((1,0,1,1,0,1),(1,1,1,0,0,0),(1,0,1,1,0,1))
        t = Tree.from_matrix(a,2)
        self.assertEqual(t.matrix(),a)
        self.assertEqual(solve(t,1,0).matrix(),a)

    def test_validation(self):
        for a in [(), ((1,),()), ((0,1),(1,0)), ((1,1,0),(1,1,1),(1,0,1)), ((1,2),)]:
            with self.assertRaises(ValueError):
                Tree.from_matrix(a)
        with self.assertRaises(ValueError):
            Tree((-1,2,1),(0,))
        with self.assertRaises(ValueError):
            solve(Tree((-1,),()),-1,0)


if __name__ == "__main__":
    unittest.main(verbosity=2)

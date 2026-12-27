"""Rooted unit-tree center optimization, exact integer arithmetic, Python 3.10+."""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from operator import index


def _ints(xs):
    return tuple(index(x) for x in xs)


@dataclass(frozen=True)
class Tree:
    """Vertex 0 is the root. Edge v enters vertex v. cols maps symbols to inputs."""
    parent: tuple[int, ...]
    rows: tuple[int, ...]
    cols: tuple[int, ...] | None = None

    def __post_init__(self):
        p, rows = _ints(self.parent), _ints(self.rows)
        n = len(p)
        cols = tuple(range(n)) if self.cols is None else _ints(self.cols)
        if not n or p[0] != -1 or any(not 0 <= u < n for u in p[1:]+rows):
            raise ValueError("Expected parent[0]=-1 and valid vertex IDs")
        if sorted(cols) != list(range(n)):
            raise ValueError("cols must be a permutation of input positions")
        object.__setattr__(self, 'parent', p)
        object.__setattr__(self, 'rows', rows)
        object.__setattr__(self, 'cols', cols)
        self.structure()

    def structure(self):
        children = [[] for _ in self.parent]
        for v in range(1, len(self.parent)):
            children[self.parent[v]].append(v)
        order, depth = [0], [0]*len(self.parent)
        for u in order:
            for v in children[u]:
                depth[v] = depth[u]+1
                order.append(v)
        if len(order) != len(self.parent):
            raise ValueError("Parent pointers contain a cycle")
        return children, order, depth

    @classmethod
    def from_matrix(cls, matrix, root_column=None):
        """Recognize binary laminar column supports with a universal column."""
        rows = [tuple(row) for row in matrix]
        if not rows or not rows[0] or any(len(r) != len(rows[0]) for r in rows):
            raise ValueError("Expected nonempty rectangular matrix")
        if any(x not in (0, 1) for row in rows for x in row):
            raise ValueError("Expected binary coefficients")
        supports = [frozenset(i for i,x in enumerate(c) if x) for c in zip(*rows)]
        universal = [j for j,s in enumerate(supports) if len(s)==len(rows)]
        if not universal or (root_column is not None and index(root_column) not in universal):
            raise ValueError("The root column must be all ones")
        root = universal[0] if root_column is None else index(root_column)
        cols = [root] + sorted((j for j in range(len(supports)) if j != root),
                               key=lambda j: (-len(supports[j]), j))
        parent, targets = [-1], [0]*len(rows)
        for v,j in enumerate(cols[1:], 1):
            s = supports[j]
            nearest = 0
            for u in range(1, v):
                t = supports[cols[u]]
                if not s.isdisjoint(t):
                    if not s <= t:
                        raise ValueError("Crossing column supports")
                    nearest = u
            parent.append(nearest)
            for i in s:
                targets[i] = v
        return cls(tuple(parent), tuple(targets), tuple(cols))

    def coefficients(self, v):
        row = [0]*len(self.parent)
        while v >= 0:
            row[self.cols[v]] = 1
            v = self.parent[v]
        return tuple(row)

    def matrix(self):
        return tuple(self.coefficients(v) for v in self.rows)


@dataclass(frozen=True)
class Route:
    source: int
    steps: tuple[int, ...]   # +v adds input cols[v], -v subtracts it
    error: int


@dataclass(frozen=True)
class Plan:
    tree: Tree
    centers: tuple[int, ...]
    prelude: tuple[int, ...]  # nonroot vertices in parent-before-child order
    routes: tuple[Route, ...]
    cost: int

    @property
    def errors(self):
        return tuple(row.error for row in self.routes)

    @property
    def private(self):
        return tuple(len(row.steps) for row in self.routes)

    def evaluate(self, x):
        """Execute the shared additions and then each independent private route."""
        if len(x) != len(self.tree.parent):
            raise ValueError("Wrong input dimension")
        p, col = self.tree.parent, self.tree.cols
        temp = {0: x[col[0]]}
        for v in self.prelude:
            temp[v] = temp[p[v]] + x[col[v]]
        exports = {v:temp[v] for v in (0,)+self.centers}
        del temp
        out = []
        for row in self.routes:
            value = exports[row.source]
            for step in row.steps:
                term = x[col[abs(step)]]
                value = value + term if step > 0 else value - term
            out.append(value)
        return tuple(out)

    def matrix(self):
        """Recover the exact binary approximant by running all basis vectors."""
        n = len(self.tree.parent)
        return tuple(zip(*(self.evaluate([int(i==j) for j in range(n)])
                           for i in range(n))))


def _local_cost(d, ids, w, budget):
    """Minimal private cost for each useful error count at this vertex."""
    cost = d*sum(w[i] for i in ids)
    costs = [cost]
    for i in sorted(ids, key=lambda i: -w[i]):
        for _ in range(min(d, budget+1-len(costs))):
            cost -= w[i]
            costs.append(cost)
    return costs


def _build(tree, centers, errors, weights, cost):
    children, order, _ = tree.structure()
    p = tree.parent
    active = set(centers)
    for v in reversed(order[1:]):
        if v in active:
            active.add(p[v])
    prelude = tuple(v for v in order[1:] if v in active)

    # predecessor pointers point toward a closest center, breaking ties stably.
    q = deque((0,)+centers)
    toward = {v:v for v in q}
    distance = {v:0 for v in q}
    while q:
        u = q.popleft()
        for v in children[u] + ([p[u]] if u else []):
            if v not in toward:
                toward[v], distance[v] = u, distance[u]+1
                q.append(v)

    # For the chosen set, reallocating the same total errors by weight is optimal.
    routes = [None]*len(tree.rows)
    for i in sorted(range(len(tree.rows)), key=lambda i: -weights[i]):
        v = tree.rows[i]
        e = min(errors, distance[v])
        errors -= e
        backward = []
        while toward[v] != v:
            u = toward[v]
            backward.append(v if p[v]==u else -u)
            v = u
        routes[i] = Route(v, tuple(reversed(backward[e:])), e)
    assert errors == 0
    return Plan(tree, centers, prelude, tuple(routes), cost)


def solve(tree: Tree, s: int, D: int, alpha=1, beta=1, weights=None) -> Plan:
    """Minimize alpha*centers + beta*shared + sum_i weights[i]*private[i]."""
    s, D, alpha, beta = _ints((s, D, alpha, beta))
    w = (1,)*len(tree.rows) if weights is None else _ints(weights)
    if len(w)!=len(tree.rows) or min((s, D, alpha, beta)+w) < 0:
        raise ValueError("Expected nonnegative parameters and one weight per row")
    children, order, depth = tree.structure()
    s = min(s, len(order)-1)
    D = min(D, sum(depth[v] for v in tree.rows))
    sites = [[] for _ in order]
    for i,v in enumerate(tree.rows):
        sites[v].append(i)
    # Tables keyed by (parent distance, own distance) then (exports, errors).
    # Entries store (cost, center bitset). Edge to parent is charged by parent.
    tables = {}
    for v in reversed(order):
        table = {}
        for a in range(depth[v]+1):
            k0 = int(v != 0 and a == 0)
            if k0 > s:
                continue
            costs = _local_cost(a, sites[v], w, D)
            parents = [-1] if not v else range(max(0,a-1), min(depth[v]-1,a+1)+1)
            for p in parents:
                has_descent = a==0 or p==a-1
                states = {(k0,e,has_descent):(alpha*k0+c,k0<<v)
                          for e,c in enumerate(costs)}
                for u in children[v]:
                    new = {}
                    for b in range(max(0,a-1), a+2):
                        child = tables[u].get((a,b), {})
                        for (j,f),(c1,m1) in child.items():
                            add = c1 + (beta if j else 0)
                            for (k,e,flag),(c,m) in states.items():
                                if k+j>s or e+f>D:
                                    continue
                                key = k+j,e+f,flag or b==a-1
                                val = c+add,m|m1
                                if key not in new or val < new[key]:
                                    new[key] = val
                    states = new
                table[p,a] = {(k,e):val for (k,e,ok),val in states.items() if ok}
        tables[v] = table
        for u in children[v]:
            del tables[u]
    cost, e, k, mask = min((cost,e,k,mask) for (k,e),(cost,mask)
                           in tables[0][-1,0].items())
    centers = tuple(v for v in range(1,len(order)) if mask>>v & 1)
    plan = _build(tree, centers, e, w, cost)
    assert len(centers)==k and sum(plan.errors)==e
    assert alpha*k + beta*len(plan.prelude) + sum(t*g for t,g in zip(w,plan.private)) == cost
    return plan

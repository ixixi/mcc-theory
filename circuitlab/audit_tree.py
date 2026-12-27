"""Exhaustive finite Pareto check for rooted path-sum circuits over GF(2)."""
from __future__ import annotations

import argparse
import hashlib
import itertools as it
import json
from operator import itemgetter
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPECTED = HERE / "expected.json"


def require(value, context):
    if not value:
        raise AssertionError(context)


def rooted_trees(n):
    """One topological labeling per unlabeled rooted tree, n edges."""
    def shape(u, children):
        return tuple(sorted(shape(v, children) for v in children[u]))
    seen = set()
    for parent in it.product(*(range(v) for v in range(1, n + 1))):
        children = [[] for _ in range(n + 1)]
        for v, u in enumerate(parent, 1):
            children[u].append(v)
        key = shape(0, children)
        if key not in seen:
            yield parent
            seen.add(key)


def targets(parent):
    rows = [1]  # common x0
    for i, u in enumerate(parent, 1):
        rows.append(rows[u] ^ (1 << i))
    return tuple(rows)


def anchors(parent, rows):
    """Return every canonical resource vector (s, h, g_1+e_1, ..., g_n+e_n)."""
    n = len(parent)
    points = set()
    for selected in range(1 << n):
        centers = [1]
        subtree = 0
        for i in range(1, n+1):
            if selected & (1 << (i-1)):
                centers.append(rows[i])
                subtree |= rows[i] ^ 1
        # Build only the root-subtree. Count its actual XORs.
        generated, h = {1}, 0
        for i, u in enumerate(parent, 1):
            if subtree & (1 << i):
                require(rows[u] in generated, (parent, selected, u))
                generated.add(rows[u] ^ (1 << i))
                h += 1
        require(set(centers) <= generated, (parent, selected))
        ds = tuple(min((t ^ a).bit_count() for a in centers) for t in rows[1:])
        points.add((len(centers)-1, h, *ds))
    return points


def synthesis(n, units):
    """Full prelude BFS up to n-1 gates. All subsets can be exported."""
    best, states, counts = {(): 0}, {()}, [1]
    for h in range(1, n):
        reached = set()
        for previous in states:
            available = units + previous
            new = {a ^ b for a, b in it.combinations(available, 2)}
            for value in new.difference(available):
                reached.add(tuple(sorted((*previous, value))))
        # Include export sets omitting intermediate results.
        for state in reached:
            best[state] = h
            for s in range(1, h):
                for exposed in it.combinations(state, s):
                    best.setdefault(exposed, h)
        counts.append(len(reached))
        states = reached
    return best, counts


def private_table(n):
    """For each XOR of j exports, evaluate every direct input subset.
    Pack all targets into bytes as monotone unary codes, so OR takes min.
    """
    width = 1 << (n+1)
    table = []
    checks = 0
    for j in range(n):
        values = []
        for y in range(width):
            packed = 0
            for t in range(1, width, 2):
                exact = max(0, j + (y ^ t).bit_count() - 1)
                approximate = min(
                    max(0, j + p.bit_count() - 1) + (t ^ y ^ p).bit_count()
                    for p in range(width))
                require(exact == approximate, (n, j, y, t))
                checks += 1
                packed |= ((1 << max(0, n-approximate))-1) << (8*(t >> 1))
            values.append(packed)
        table.append(values)
    return table, checks


def dictionaries(pool, n, table):
    """All export sets of size <n, every subset of their exports as leaves."""
    def visit(start, exports, choices, score):
        yield exports, score.to_bytes(1 << n, "little")
        if len(exports) == n-1:
            return
        for i in range(start, len(pool)):
            v = pool[i]
            new_choices = [(j+1, y ^ v) for j, y in choices]
            new_score = score
            for j, y in new_choices:
                new_score |= table[j][y]
            yield from visit(i+1, exports+(v,), choices+new_choices, new_score)
    yield from visit(0, (), [(0, 0)], table[0][0])


def frontier(points):
    best = []
    for p in sorted(points):
        if not any(all(a <= b for a, b in zip(q, p)) for q in best):
            best.append(p)
    return best


def check(n):
    units = tuple(1 << i for i in range(n+1))
    nontrivial = tuple(i for i in range(1, 1 << (n+1)) if i not in units)
    costs, counts = synthesis(n, units)
    trees = [(p, targets(p)) for p in rooted_trees(n)]
    candidates = [set() for _ in trees]
    # If h>=n and s>=n, all n exact nonroot outputs can be exported.
    for points in candidates:
        points.add((n, n, *([0]*n)))
    n_dict = 0
    num_checks = 0
    if n:
        table, num_checks = private_table(n)
        # The root has zero private cost, so omit it in the vectors.
        projections = [itemgetter(*(x >> 1 for x in rows[1:])) for _, rows in trees]
        buckets = {(s, h): [(f, set()) for f in projections]
                   for s in range(n) for h in range(s, n+1)}
        for exports, optimum in dictionaries(nontrivial, n, table):
            # Optimistically charge n to EVERY set not seen before n.
            # Thus even arbitrary longer preludes are covered.
            key = len(exports), costs.get(exports, n)
            for project, patterns in buckets[key]:
                patterns.add(project(optimum))
            n_dict += 1
        for (s, h), groups in buckets.items():
            for idx, (_, patterns) in enumerate(groups):
                for pattern in patterns:
                    pattern = (pattern,) if n == 1 else pattern
                    private = tuple(n - x.bit_count() for x in pattern)
                    candidates[idx].add((s, h, *private))
    rows_check, total = [], 0
    for (parent, rows), general in zip(trees, candidates):
        baseline = frontier(anchors(parent, rows))
        actual = frontier(general)
        require(baseline == actual, (parent, baseline, actual))
        total += len(baseline)
        rows_check.append([parent, actual])
    return {
        "edges": n, "rooted_trees": len(trees), "prelude_states_by_gate_count": counts,
        "exposed_sets_cost_below_n": len(costs) if n else 0,
        "all_export_sets_size_below_n": n_dict,
        "private_hamming_table_checks": num_checks,
        "pareto_vectors": total,
        "pareto_sha256": hashlib.sha256(json.dumps(rows_check, separators=(',', ':')).encode()).hexdigest(),
    }


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--max-edges', type=int, choices=range(6), default=5)
    cli.add_argument('--check', action='store_true', help='compare with supplied results')
    args = cli.parse_args()
    report = [check(n) for n in range(args.max_edges+1)]
    if args.check:
        require(json.loads(EXPECTED.read_text(encoding='utf-8'))[:len(report)] == report,
                'Mismatch with expected.json')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()

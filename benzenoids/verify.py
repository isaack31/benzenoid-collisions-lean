"""Exact certificates for three distance polynomials. Python >= 3.10, no packages."""
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import combinations
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
DIRECTIONS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
A = {(0, 0), (0, 1), (0, 2), (1, -1), (2, -1)}


def require(test, message):
    if not test:
        raise ValueError(message)


def small(h):
    require(h in (9, 10), "the two small examples use h=9 or 10")
    shared = {(0, 0), (0, 1), (0, 2), (1, -2), (1, -1), (1, 0), (2, -3), (2, -2)}
    if h == 10:
        shared.add((0, 3))
    return shared | {(2, -4)}, shared | {(3, -4)}


def family(n):
    require(n >= 1, "at least one central hexagon")
    middle = {(-j, 0) for j in range(1, n + 1)}
    left = {(-n - 1 - x, -y) for x, y in A}
    reflected = {(x + y, -y) for x, y in A}
    return left | middle | A, left | middle | reflected


def corner(*cells):
    # A vertex of the honeycomb is incident with exactly three lattice cells.
    return tuple(sorted(cells))


def graph(cells):
    g = defaultdict(set)
    for x, y in sorted(cells):
        adj = [(x + i, y + j) for i, j in DIRECTIONS]
        ring = [corner((x, y), adj[j - 1], adj[j]) for j in range(6)]
        for j, v in enumerate(ring):
            u = ring[j - 1]
            g[u].add(v)
            g[v].add(u)
    require(sum(map(len, g.values())) // 2 - len(g) + 1 == len(cells), "hole")
    return dict(g)


def edges(g):
    return [(u, v) for u in g for v in g[u] if u < v]


def distances(g, u):
    row = {u: 0}
    queue = deque([u])
    while queue:
        v = queue.popleft()
        for w in g[v]:
            if w not in row:
                row[w] = row[v] + 1
                queue.append(w)
    require(len(row) == len(g), "disconnected graph")
    return row


def signatures(g):
    es = edges(g)
    nodes = list(g)
    vertices = [distances(g, u) for u in nodes]
    on_edges = [[min(row[a], row[b]) for a, b in es] for row in vertices]
    th, pi, sg, sz = Counter(), Counter(), Counter(), Counter()
    for row in vertices:
        th[sum(row.values())] += 1
    for i, j in combinations(range(len(g)), 2):
        a, b = vertices[i], vertices[j]
        p = sum(a[w] < b[w] for w in g) * sum(a[w] > b[w] for w in g)
        sg[p] += 1
        if a[nodes[j]] == 1:
            sz[p] += 1
        pi[sum(x != y for x, y in zip(on_edges[i], on_edges[j]))] += 1
    return {3: sz, 4: th, 6: pi, 13: sg}


def matchings(g):
    """Polynomial in z, indexed by number of matching edges, all signs positive."""
    @cache
    def solve(s):
        if not s:
            return (1,)
        u = min(s, key=lambda x: (len(g[x] & s), x))
        rest = s - {u}
        p = list(solve(rest))
        for v in g[u] & s:
            for i, c in enumerate(solve(rest - {v}), 1):
                if i == len(p):
                    p.append(0)
                p[i] += c
        return tuple(p)

    result = solve(frozenset(g))
    solve.cache_clear()
    return result


def minus(a, b):
    p = [0] * max(len(a), len(b))
    for k, c in enumerate(a):
        p[k] += c
    for k, c in enumerate(b):
        p[k] -= c
    while p and not p[-1]:
        p.pop()
    return p


def check_wing():
    g = graph(A)
    a, b = (corner((-1, 0), (0, 0), c) for c in [(0, -1), (-1, 1)])
    x, y = distances(g, a), distances(g, b)
    vp = Counter((x[w], y[w]) for w in g if w not in (a, b))
    ep = Counter((min(x[u], x[v]), min(y[u], y[v]))
                 for u, v in edges(g) if {u, v} != {a, b})
    for histogram, first, counts in [(vp, 1, [1, 2, 2, 2, 2, 1]),
                                     (ep, 0, [1, 2, 2, 3, 2, 2])]:
        expected = Counter()
        for r, k in enumerate(counts, first):
            expected[r, r + 1] = expected[r + 1, r] = k
        if histogram is ep:
            expected[2, 2] += 1
        require(histogram == expected, "wing distances")
    # Deleting b counts the states 00 and 10. Deleting a counts 00 and 01.
    def delete(v):
        return {u: g[u] - {v} for u in g if u != v}
    delta = minus(matchings(delete(b)), matchings(delete(a)))
    require(delta == [0] * 5 + [1, 10, 35, 51, 28, 5], "wing imbalance")
    return delta


def check_examples():
    d = check_wing()
    square = [0] * (2 * len(d) - 1)
    for i, x in enumerate(d):
        for j, y in enumerate(d):
            square[i + j] += x * y
    for h in (9, 10, 11, 12, 13, 16):
        s, t = small(h) if h < 11 else family(h - 10)
        g, f = graph(s), graph(t)
        require(len(s) == len(t) == h and len(g) == len(f), "sizes")
        require(signatures(g) == signatures(f), "distance polynomials")
        p, q = matchings(g), matchings(f)
        if h < 11:
            counts = {9: (59356292, 59356392), 10: (484788072, 484788952)}
            require((sum(p), sum(q)) == counts[h], "small matching counts")
        else:
            require(len(g) == 4*h+2, "not catacondensed")
            require(minus(p, q) == [0] * (2*(h-10)) + square, "matching identity")
        print(f"h={h:2}  V={len(g)}  E={len(edges(g))}  P03,P04,P06,P13 equal"
              f"  P05(1)={sum(p)}, {sum(q)}")


def check_census():
    lines = (HERE / "census.txt").read_text().splitlines()
    rows = [list(map(int, line.split())) for line in lines[1:]]
    simple = [1, 1, 3, 7, 22, 81, 331, 1435, 6505, 30086, 141229]
    cata = [1, 1, 2, 5, 12, 36, 118, 411, 1489, 5572, 21115]
    require([r[0] for r in rows] == list(range(1, 12)), "missing layers")
    require([r[2] for r in rows] == simple, "OEIS A018190")
    require([r[3] for r in rows] == cata, "OEIS A038142")
    classes = defaultdict(set)
    for line in (HERE / "ties.txt").read_text().splitlines():
        h, key, a, b = line.split()
        group = classes[int(h), int(key)]
        for data in [a, b]:
            cells = frozenset((int(x), int(y)) for x, y in re.findall(
                r'\((-?\d+),(-?\d+)\)', data))
            require(len(cells) == int(h), "bad shape")
            group.add(cells)
    repeats = Counter()
    for (h, _), group in classes.items():
        graphs = [graph(s) for s in group]
        p = [signatures(g) for g in graphs]
        require(all(v == p[0] for v in p), "repeat differs on a distance polynomial")
        require(len({sum(matchings(g)) for g in graphs}) == len(group), "P05(1) tie")
        repeats[h] += len(group) - 1
    for h, _, s, c, th, pi, sg, joint, ct, cp, cs, cj in rows:
        require(s - repeats[h] == sg == joint, "missing repeat")
        require((joint == s) == (h < 9) and (cj == c) == (h < 11), "threshold")
        require(min(th, pi, sg) == s if h < 9 else max(th, pi, sg) < s, "all shapes")
        require(cs == cj and ((ct == c) == (cp == c) == (h < 10)), "catacondensed")
    print(f"{sum(simple)} benzenoids, {sum(repeats.values())} P13 repeats."
          " All separated by P05(1) at fixed h.")


if __name__ == "__main__":
    check_examples()
    check_census()
    if len(sys.argv) > 1:
        from supplement import audit
        audit(Path(sys.argv[1]), signatures, matchings, require)

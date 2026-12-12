"""Reproduce the three Lean files in a scratch directory and compare their text.

Nothing emitted by Python is accepted as evidence by Lean. The only choices
made here are coordinates, vertex names, proposed distances and intermediate
polynomial data. Every assertion, including the coordinate-to-graph conversion,
is a theorem checked by the kernel.
"""
from collections import deque
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verify import DIRECTIONS, family, small


def growth_order(cells):
    """Lean checks growth by peeling cells from the front."""
    order = [min(cells)]
    while len(order) < len(cells):
        order.append(min(
            (i, j) for i, j in cells.difference(order)
            if any((i-x, j-y) in DIRECTIONS for x, y in order)
        ))
    return order[::-1]


def geometry(cells):
    vertices, edges = [], []
    for a, b in cells:
        ring = []
        for u, v in [(1,1), (0,2), (-1,1), (-1,-1), (0,-2), (1,-1)]:
            p = (2*a+b+u, 3*b+v)
            if p not in vertices:
                vertices.append(p)
            ring.append(vertices.index(p))
        for u, v in zip(ring, ring[1:] + ring[:1]):
            side = (min(u,v), max(u,v))
            if side not in edges:
                edges.append(side)
    n = len(vertices)
    adj = [set() for _ in vertices]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    rows = []
    for source in range(n):
        d = {source: 0}
        queue = deque([source])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if v not in d:
                    d[v] = d[u] + 1
                    queue.append(v)
        if len(d) != n or max(d.values()) >= 64:
            raise ValueError("the six-bit distance table is not applicable")
        rows.append([d[i] for i in range(n)])
    return edges, rows


def exponent_rows(edges, rows):
    edge_rows = [[min(row[u], row[v]) for u, v in edges] for row in rows]

    def pi(i, j):
        return sum(a != b for a, b in zip(edge_rows[i], edge_rows[j]))

    def sg(i, j):
        left = sum(a < b for a, b in zip(rows[i], rows[j]))
        right = sum(a > b for a, b in zip(rows[i], rows[j]))
        return left * right

    return {key: [[f(u,v) for v in range(u)] for u in range(len(rows))]
            for key, f in [('06', pi), ('13', sg)]}


def pretty(items, size):
    parts = [', '.join(str(x).replace(' ', '') for x in items[i:i+size])
             for i in range(0, len(items), size)]
    return '[\n    ' + ',\n    '.join(parts) + ']'


def blocks(rows, key, label):
    """Group consecutive rows into blocks of at most 120 pairs."""
    chunks, text = [], []
    i = 0
    while i < len(rows):
        j = i + 1
        while j < len(rows) and (j-i+1)*(i+j)//2 <= 120:
            j += 1
        name = f'block{key}{label}_{i}'
        chunks.append(name)
        values = [v for row in rows[i:j] for v in row]
        text.append(f'''private theorem {name} :
    pairRows (score{key} g{label} d{label}) {list(range(i,j))} = {pretty(values,20)} :=
  by decide +kernel

''')
        i = j
    while len(chunks) > 1:
        pairs = zip(chunks[::2], chunks[1::2])
        chunks = [f'(appendRows {a} {b})' for a, b in pairs] + chunks[2*(len(chunks)//2):]
    text.append(f'''def vals{key}{label} : List Nat := {pretty(sum(rows,[]),20)}

theorem computed{key}{label} : p{key} g{label} d{label} = vals{key}{label} :=
  {chunks[0]}

''')
    return ''.join(text)


def certificate(h):
    sides = small(h) if h < 11 else family(1)
    out = [f'''import Benzenoid
/-!
Generated certificate. The cell sets are the only mathematical inputs.
Lean verifies both edge lists directly from the coordinates. Each proposed
distance is stored in six bits, in row-major order starting at the low bit.
The path lemmas check every entry. The auxiliary exponent lists are also
verified, in small blocks to reduce peak memory during kernel checking.
-/
namespace Benzenoid.H{h}
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
''']
    tables = {}
    for label, cells in zip('AB', sides):
        order = growth_order(cells)
        edges, rows = geometry(order)
        tables[label] = exponent_rows(edges, rows)
        n = len(rows)
        packed = sum(d << (6*(n*u+v)) for u, row in enumerate(rows)
                     for v, d in enumerate(row))
        out.append(f'''
def cells{label} : List Cell := {pretty(order,7)}
def g{label} : Graph := ⟨{n}, {pretty(edges,9)}⟩
def packed{label} : Nat := {hex(packed)}
def d{label} (u v : Nat) : Nat := (packed{label} >>> (6*({n}*u+v))) &&& 63

theorem graph{label} : molecule cells{label} = g{label} := by decide +kernel
theorem shape{label} : Shape {h} cells{label} := by
  unfold Shape
  rw [graph{label}]
  exact ⟨rfl, by decide +kernel, grows (by decide +kernel),
    by decide +kernel, by decide +kernel⟩
theorem metric{label} : IsMetric g{label} d{label} :=
  metric_of_valid (by decide +kernel)
''')
        if h == 11:
            out.append(f'theorem cata{label} : TreeGrowth cells{label} = true := by decide +kernel\n')
    m = 443 if h < 11 else 327
    out.append(f'''
theorem noniso : ¬ Isomorphic gA gB :=
  Benzenoid.noniso 6 {m} (by decide +kernel) (by decide +kernel)

theorem equal04 : CoeffEq (p04 gA dA) (p04 gB dB) :=
  coeff_of_ordered (by decide +kernel)

''')
    for key in ('06', '13'):
        for label in 'AB':
            out.append(blocks(tables[label][key], key, label))
        out.append(f'''theorem equal{key} : CoeffEq (p{key} gA dA) (p{key} gB dB) := by
  rw [computed{key}A, computed{key}B]
  exact coeff_of_ordered (by decide +kernel)

''')
    extra = 'TreeGrowth cellsA = true ∧ TreeGrowth cellsB = true ∧\n    ' if h == 11 else ''
    args = 'cataA, cataB, ' if h == 11 else ''
    out.append(f'''theorem collision : Collision cellsA cellsB := by
  unfold Collision
  rw [graphA, graphB]
  exact ⟨noniso, dA, dB, metricA, metricB, equal04, equal06, equal13⟩

theorem witness : Shape {h} cellsA ∧ Shape {h} cellsB ∧
    {extra}Collision cellsA cellsB :=
  ⟨shapeA, shapeB, {args}collision⟩

end Benzenoid.H{h}
''')
    return ''.join(out)


if __name__ == '__main__':
    for size in (9, 10, 11):
        path = HERE / f'Benz{size}.lean'
        if path.read_text() != certificate(size):
            raise SystemExit(f'certificate differs from {path.name}')
        print(f'{path.name} agrees with the cells in verify.py')

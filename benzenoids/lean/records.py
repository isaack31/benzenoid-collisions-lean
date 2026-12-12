"""Generate Lean statements for the supplied finite score lists.

The graph enumeration and assignment of records are *not* Lean proofs.
This script checks the lengths and the field bounds before packing. Lean
recomputes the cubic sums and checks that every list has distinct scores.
"""
from collections import defaultdict
from pathlib import Path
import sys

COUNTS = [1, 1, 3, 7, 22, 81, 331, 1435, 1489, 5572]


def records(lines):
    data = defaultdict(list)
    for line in lines:
        if not line.startswith("record "):
            continue
        _, *fields = line.split()
        h, moment, *a = map(int, fields)
        if not (1 <= h <= 10 and 1 <= len(a) <= 42 and
                0 <= min(a) <= max(a) < 512 and 0 <= moment < 2**20):
            raise ValueError("invalid input for packed score")
        packed = (sum(x << (9*i) for i, x in enumerate(a)) << 20) + moment
        score = (sum(x**3 for x in a) << 20) + moment
        data[h].append((score, packed))
    if [len(data[h]) for h in range(1,11)] != COUNTS:
        raise ValueError("unexpected layer sizes")
    return data


def generate(data):
    print("""import Scores
import Lean.Util.CollectAxioms
import Lean.Elab.Command
namespace Benzenoid.Records
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384""")
    for h in range(1,11):
        rows = sorted(data[h])
        prev, tree = 0, []
        for j in range(0, len(rows), 96):
            block = rows[j:j+96]
            name = f'h{h}_{j//96}'
            values = ',\n  '.join(str(v) for _,v in block)
            print(f'def {name} : List Nat := [\n  {values}]')
            hi = block[-1][0]
            print(f'theorem sorted_{name} : ascend {prev} {hi} {name} = true := by decide +kernel')
            tree.append((name, 'sorted_'+name))
            prev = hi
        while len(tree) > 1:
            old, tree = tree, []
            for j in range(0, len(old), 2):
                if j+1 == len(old):
                    tree.append(old[j])
                else:
                    (a, p), (b, q) = old[j:j+2]
                    tree.append((f'({a} ++ {b})', f'(join {p} {q})'))
        layer, proof = tree[0]
        print(f'def layer{h} := {layer}')
        print(f'theorem distinct{h} : layer{h}.length = {len(rows)} ∧ (layer{h}.map score).Nodup :=')
        print(f'  ⟨by decide +kernel, (asc_sound {proof}).1⟩')
        print(f'#print axioms distinct{h}')
    names = ', '.join(f'``distinct{h}' for h in range(1,11))
    print("open Lean in\nrun_cmd do")
    print(f'  for name in [{names}] do')
    print("""    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
end Benzenoid.Records""")


if __name__ == '__main__':
    with Path(sys.argv[1]).open() as f:
        generate(records(f))

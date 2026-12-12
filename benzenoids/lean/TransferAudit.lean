import Transfer
import Lean.Util.CollectAxioms

open Benzenoid.Transfer
#check weighted_gap
#check p05_gap
#check count_gap
#print axioms weighted_gap
#print axioms p05_gap
#print axioms count_gap

open Lean in
run_cmd do
  for name in [``transfer_gap, ``wing_eq, ``weighted_gap, ``matching_gap, ``p05_gap,
               ``count_gap, ``count_ne, ``eleven_ring_counts] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"

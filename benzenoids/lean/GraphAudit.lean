import Results
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Benzenoid
#check nine
#check ten
#check eleven
#print Witness
#print SameThree
#print axioms nine
#print axioms ten
#print axioms eleven
#print axioms finite_witnesses

open Lean in
run_cmd do
  for name in [``nine, ``ten, ``eleven, ``finite_witnesses, ``adj_iff, ``metric_of_valid,
               ``iso_walks, ``witness_of_collision] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"

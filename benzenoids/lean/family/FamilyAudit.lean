import MatchingFamily
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Benzenoid.Infinite Benzenoid.Matching

#check mem_cells_iff
#print Realized
#print Isomorphic
#print P04
#print P06
#print P13
#print pairCoeff
#print isMatching
#print matchingSet
#print P05
#check infinite_family
#check every_size
#check actual_weighted_gap
#check P05_difference
#check actual_count_gap
#check family_with_matchings

#print axioms realized
#print axioms shortest
#print axioms separated
#print axioms same04
#print axioms same06
#print axioms same13
#print axioms infinite_family
#print axioms every_size
#print axioms scan_poly
#print axioms graph_poly
#print axioms actual_weighted_gap
#print axioms P05_difference
#print axioms actual_count_gap
#print axioms family_with_matchings

open Lean in
run_cmd do
  for name in [``mem_cells_iff, ``realized, ``shortest, ``separated, ``same04, ``same06,
               ``same13, ``infinite_family, ``every_size, ``scan_wing, ``scan_join,
               ``scan_cell, ``scan_strip, ``scan_poly, ``graph_poly, ``p05_exponents,
               ``actual_weighted_gap, ``P05_difference, ``actual_count_gap,
               ``family_with_matchings] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"

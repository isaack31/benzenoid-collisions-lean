import Benz9
import Benz10
import Benz11
import Distances

/-! Explicit, unconditional witnesses. No census, transfer or other external
data appear in the statements. These are existence results, not minimality. -/
namespace Benzenoid

theorem nine : Witness 9 H9.cellsA H9.cellsB :=
  witness_of_collision H9.shapeA H9.shapeB H9.collision

theorem ten : Witness 10 H10.cellsA H10.cellsB :=
  witness_of_collision H10.shapeA H10.shapeB H10.collision

theorem eleven : Witness 11 H11.cellsA H11.cellsB ∧
    TreeGrowth H11.cellsA = true ∧ TreeGrowth H11.cellsB = true :=
  ⟨witness_of_collision H11.shapeA H11.shapeB H11.collision, H11.cataA, H11.cataB⟩

theorem finite_witnesses :
    (∃ s t, Witness 9 s t) ∧ (∃ s t, Witness 10 s t) ∧
    (∃ s t, Witness 11 s t ∧ TreeGrowth s = true ∧ TreeGrowth t = true) :=
  ⟨⟨_, _, nine⟩, ⟨_, _, ten⟩, ⟨_, _, eleven⟩⟩

end Benzenoid

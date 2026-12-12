import StripDefs

/-! Local certificates, checked by reduction, for the 22-vertex wing.
The 26th edge is the gate, owned by the strip at assembly time. -/
namespace Benzenoid.Infinite

def localEnds (e : Fin 26) : Fin 22 × Fin 22 :=
  if h : e.val < 25 then wingEdge ⟨e.val,h⟩ else (20,21)

def localAdj (i j : Fin 22) : Prop :=
  ∃ e, localEnds e = (i,j) ∨ localEnds e = (j,i)

instance (i j : Fin 22) : Decidable (localAdj i j) := by
  unfold localAdj
  infer_instance

def close (x y : ℕ) : Prop := x ≤ y+1 ∧ y ≤ x+1
instance (x y : ℕ) : Decidable (close x y) := by unfold close; infer_instance

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem wd_symm : ∀ i j, wd i j = wd j i := by decide +kernel
theorem wd_self : ∀ i, wd i i = 0 := by decide +kernel
theorem wd_gate : ∀ i b, wd (ix i) (gi b) = rad i + pen (near i) b := by decide +kernel
theorem wd_gg : ∀ a b, wd (gi a) (gi b) = pen a b := by decide +kernel
theorem wd_lip : ∀ (i : Fin 22) (e : Fin 26),
    close (wd i (localEnds e).1) (wd i (localEnds e).2) := by decide +kernel
theorem wd_prec : ∀ (i j : Fin 22), i ≠ j →
    ∃ k, localAdj k j ∧ wd i j = wd i k + 1 := by decide +kernel

theorem wing_orientation : ∀ e, (wingEdge e).1.val < 20 ∧ (wingEdge e).1 < (wingEdge e).2 := by
  decide +kernel
theorem wing_unique : ∀ e e', wingEdge e = wingEdge e' → e = e' := by decide +kernel

end Benzenoid.Infinite

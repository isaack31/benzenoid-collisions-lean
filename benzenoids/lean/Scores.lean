import Std
/-! Distinctness of supplied transmission records ONLY.
    A record packs 42 (zero-padded) natural transmissions in 9-bit fields and
    the sum of all P13 exponents in its low 20 bits. No graph completeness or
    graph-to-record correspondence is claimed here. -/
namespace Benzenoid.Records
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def cubic (s : Nat) : Nat → Nat
 | 0 => 0
 | i+1 => let t := s &&& 511; t*t*t + cubic (s >>> 9) i

def score (s : Nat) := (cubic (s >>> 20) 42 <<< 20) + (s &&& 1048575)

def ascend (prev hi : Nat) : List Nat → Bool
 | [] => decide (prev ≤ hi)
 | n :: ns => let x := score n; decide (prev < x) && ascend x hi ns

theorem asc_sound {s : List Nat} {b hi : Nat} (h : ascend b hi s = true) :
     (s.map score).Nodup ∧ ∀ x ∈ s.map score, b < x := by
  induction s generalizing b with
  | nil => simp
  | cons a t ih =>
    simp only [ascend, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hn, hu⟩ := ih h.2
    rw [List.map_cons]
    refine ⟨List.nodup_cons.mpr ⟨?_,hn⟩, ?_⟩
    · exact fun ha => Nat.lt_irrefl _ (hu _ ha)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact Nat.lt_trans h.1 (hu x hx)

theorem weaken {b b' hi : Nat} {s : List Nat} (le : b ≤ b') (h : ascend b' hi s = true) :
    ascend b hi s = true := by
  cases s with
  | nil =>
    simp [ascend] at h ⊢
    exact Nat.le_trans le h
  | cons a t =>
    simp [ascend] at h ⊢
    exact ⟨Nat.lt_of_le_of_lt le h.1,h.2⟩

theorem join {b m hi : Nat} {s t : List Nat} (h : ascend b m s = true)
    (k : ascend m hi t = true) : ascend b hi (s ++ t) = true := by
  induction s generalizing b with
  | nil =>
    simp [ascend] at h
    exact weaken h k
  | cons a s ih =>
    simp [ascend] at h ⊢
    exact ⟨h.1, ih h.2⟩

end Benzenoid.Records

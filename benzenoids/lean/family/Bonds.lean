import StripMetric

/-!
The stored orientations increase a common rank. Hence no bond is a
loop, and undirected uniqueness reduces to injectivity of ordered ends.
-/
namespace Benzenoid.Infinite
variable {n : ℕ}

private def bondRank : V n → ℕ
  | .inl (_,i) => i.val
  | .inr (k,b) => 20 + 2*k.val + if b then 1 else 0

private theorem bond_increases (f : Bool) (e : E n) :
    bondRank (ends f e).1 < bondRank (ends f e).2 := by
  rcases e with ⟨s,i⟩ | k | ⟨k,b⟩
  · obtain ⟨hi,hlt⟩ := wing_orientation i
    change (wingEdge i).1.val < (wingEdge i).2.val at hlt
    by_cases hj : (wingEdge i).2.val < 20
    · simpa only [ends, emb, dif_pos hi, dif_pos hj, bondRank] using hlt
    · simp only [ends, emb, dif_pos hi, dif_neg hj, gate, bondRank]
      omega
  · simp [ends,bondRank]
  · simp only [ends,bondRank]
    omega

theorem no_loops (f : Bool) (e : E n) : (ends f e).1 ≠ (ends f e).2 := by
  intro h
  have hh := bond_increases f e
  rw [h] at hh
  exact Nat.lt_irrefl _ hh

theorem emb_injective (n : ℕ) (f s : Bool) :
    Function.Injective (emb n f s) := by
  intro i j h
  rcases parts i with ⟨i,rfl⟩ | ⟨b,rfl⟩ <;>
    rcases parts j with ⟨j,rfl⟩ | ⟨c,rfl⟩ <;>
    simp [emb_ix,emb_gi,gate] at h
  · rw [h]
  · have hb := congrArg (lane f s) h
    rw [lane_inv,lane_inv] at hb
    rw [hb]

private theorem oriented_unique (f : Bool) :
    Function.Injective (ends (n := n) f) := by
  rintro (⟨s,i⟩ | k | ⟨k,b⟩) (⟨t,j⟩ | l | ⟨l,c⟩) h
  · simp only [ends, Prod.mk.injEq] at h
    have hs := h.1
    simp only [emb, dif_pos (wing_orientation i).1,
      dif_pos (wing_orientation j).1, Sum.inl.injEq, Prod.mk.injEq] at hs
    obtain rfl := hs.1
    have eq := wing_unique i j (Prod.ext (emb_injective n f s h.1) (emb_injective n f s h.2))
    rw [eq]
  · simp [ends,emb,(wing_orientation i).1] at h
  · simp [ends,emb,(wing_orientation i).1] at h
  · simp [ends,emb,(wing_orientation j).1] at h
  · simp [ends, Fin.ext_iff] at h ⊢
    omega
  · simp [ends, Fin.ext_iff] at h
    omega
  · simp [ends,emb,(wing_orientation j).1] at h
  · simp [ends, Fin.ext_iff] at h
    omega
  · simp [ends, Fin.ext_iff] at h ⊢
    exact h

theorem edge_unique (f : Bool) (e e' : E n)
    (h : ends f e = ends f e' ∨ ends f e = (ends f e').swap) : e = e' := by
  rcases h with h | h
  · exact oriented_unique f h
  · have hin := bond_increases f e
    rw [h] at hin
    exact False.elim (Nat.lt_asymm (bond_increases f e') hin)

end Benzenoid.Infinite

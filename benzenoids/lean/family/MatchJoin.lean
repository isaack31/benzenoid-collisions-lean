import MatchWingBase

/-! Join two components on a common gate. Occupying a gate endpoint on both
sides is forbidden. When neither side occupies either endpoint, the final
edge may be chosen, or its two vertices may be left free. -/
namespace Benzenoid.Matching

open Benzenoid.Transfer
variable {R α : Type*} [CommRing R] [DecidableEq α]

private theorem scan_zero_on (z : R) (es : List (α × α)) (u : List α)
    (k : List α → R) (h : ∀ t : List α, k (t ++ u) = 0) : scan z es u k = 0 := by
  have hh := scan_factor z 0 es u u k k (fun _ _ => Iff.rfl)
    (fun t _ => by rw [h t, zero_mul])
  simpa only [zero_mul] using hh

/-- Block endpoints by testing disjointness in the final continuation.
This makes the second component available in its usual open state. -/
private theorem scan_blocked (z : R) (es : List (α × α)) (u m : List α)
    (k : List α → R) (hu : ∀ v ∈ u, v ∉ m) :
    scan z es (u ++ m) k = scan z es u
      (fun t => if ∀ v ∈ t, v ∉ m then k (t ++ m) else 0) := by
  induction es generalizing u with
  | nil => simp only [scan,if_pos hu]
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    rw [scan,scan,ih u hu]
    by_cases busy : a ∈ u ∨ b ∈ u
    · have h : a ∈ u ++ m ∨ b ∈ u ++ m :=
        busy.imp (fun g => List.mem_append.mpr (.inl g)) (fun g => List.mem_append.mpr (.inl g))
      rw [if_pos busy,if_pos h]
    rw [if_neg busy]
    by_cases forbidden : a ∈ m ∨ b ∈ m
    · have h : a ∈ u ++ m ∨ b ∈ u ++ m :=
        forbidden.imp (fun g => List.mem_append.mpr (.inr g)) (fun g => List.mem_append.mpr (.inr g))
      rw [if_pos h]
      have zero : scan z es (a :: b :: u)
          (fun t => if ∀ v ∈ t, v ∉ m then k (t ++ m) else 0) = 0 := by
        apply scan_zero_on
        intro t
        apply if_neg
        intro ok
        rcases forbidden with bad | bad
        · exact ok a (by simp) bad
        · exact ok b (by simp) bad
      rw [zero,mul_zero]
    · have h : ¬(a ∈ u ++ m ∨ b ∈ u ++ m) := by
        simp only [List.mem_append]
        simp only [not_or] at forbidden busy
        simp [busy,forbidden]
      rw [if_neg h, ← List.cons_append, ← List.cons_append]
      have fresh : ∀ v ∈ a :: b :: u, v ∉ m := by
        simp only [List.mem_cons,forall_eq_or_imp]
        exact ⟨(not_or.mp forbidden).1,(not_or.mp forbidden).2,hu⟩
      rw [ih _ fresh]

private def gateWeight (x z : R) (i j s t : Bool) : R :=
  if (i && s) || (j && t) then 0
  else if i || s then (if j || t then 1 else x)
  else if j || t then x else x^2 + z

private theorem join_dot (x z : R) (l r : State R) :
    dot r (fun i j => dot l (gateWeight x z i j)) = join x z l r := by
  simp [dot,gateWeight,join]
  ring

omit [DecidableEq α] in
private theorem mask_ok (a b : α) (i j : Bool) (t : List α) :
    (∀ v ∈ t, v ∉ mask a b i j) ↔ ¬ (a ∈ t ∧ i = true ∨ b ∈ t ∧ j = true) := by
  constructor
  · intro h
    rintro (⟨ha,hi⟩|⟨hb,hj⟩)
    · exact h a ha ((mem_mask _ _ _ _ _).mpr (.inl ⟨rfl,hi⟩))
    · exact h b hb ((mem_mask _ _ _ _ _).mpr (.inr ⟨rfl,hj⟩))
  · intro h v hin hv
    rcases (mem_mask _ _ _ _ _).mp hv with ⟨rfl,hi⟩|⟨rfl,hj⟩
    · exact h (.inl ⟨hin,hi⟩)
    · exact h (.inr ⟨hin,hj⟩)

private theorem scan_left (x z : R) (fs : List (α × α)) (qs : List α)
    (a b : α) (l : State R)
    (hl : ∀ k, scan z fs [] (finish x qs a b k) = dot l k)
    (hab : a ≠ b) (hq : ∀ v ∈ qs, v ∉ [a,b]) (i j : Bool) :
    scan z (fs ++ [(a,b)]) (mask a b i j) (free x (qs ++ [a,b])) =
      dot l (gateWeight x z i j) := by
  rw [scan_append, ← hl]
  have pull := scan_blocked z fs [] (mask a b i j)
    (fun t => scan z [(a,b)] t (free x (qs ++ [a,b]))) (by simp)
  rw [List.nil_append] at pull
  rw [pull]
  apply scan_congr
  intro t _
  have unchanged (v : α) (h : v ∈ qs) : v ≠ a ∧ v ≠ b := by
    simpa using hq v h
  have f0 : free x qs (t ++ mask a b i j) = free x qs t := by
    apply free_congr
    intro v hv
    simp [mem_mask,(unchanged v hv).1,(unchanged v hv).2]
  have f1 : free x qs (a :: b :: (t ++ mask a b i j)) = free x qs t := by
    apply free_congr
    intro v hv
    simp [mem_mask,(unchanged v hv).1,(unchanged v hv).2]
  simp only [scan,free_append,f0,f1,finish,mask_ok]
  by_cases ha : a ∈ t <;> by_cases hb : b ∈ t <;>
    cases i <;> cases j <;>
    simp [gateWeight,free,mem_mask,ha,hb,hab,Ne.symm hab]
  ring

omit [DecidableEq α] in
private theorem vertices_append (es fs : List (α × α)) :
    vertices (es ++ fs) = vertices es ++ vertices fs := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨c,d⟩
    simp only [List.cons_append,vertices,ih]

theorem scan_join (x z : R) (es fs : List (α × α)) (ps qs : List α)
    (a b : α) (r l : State R)
    (hr : ∀ k, scan z es [] (finish x ps a b k) = dot r k)
    (hl : ∀ k, scan z fs [] (finish x qs a b k) = dot l k)
    (hab : a ≠ b)
    (hs : ∀ v ∈ vertices es, v = a ∨ v = b ∨ v ∈ ps)
    (ht : ∀ v ∈ vertices fs, v = a ∨ v = b ∨ v ∈ qs)
    (hp : ∀ v ∈ ps, v ∉ qs ++ [a,b]) (hq : ∀ v ∈ qs, v ∉ [a,b]) :
    scan z (es ++ (fs ++ [(a,b)])) [] (free x (ps ++ (qs ++ [a,b]))) =
      join x z l r := by
  have disjoint : ∀ v ∈ ps, v ∉ vertices (fs ++ [(a,b)]) ++ (qs ++ [a,b]) ++ [a,b] := by
    intro v hv
    have no := hp v hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at no
    have nfs : v ∉ vertices fs := by
      intro m
      rcases ht v m with h|h|h
      · exact no.2.1 h
      · exact no.2.2 h
      · exact no.1 h
    simp [vertices_append,vertices,nfs,no.1,no.2.1,no.2.2]
  have e := peel x z es (fs ++ [(a,b)]) ps (qs ++ [a,b]) [] a b a b r
    (fun _ _ => 1) hr (by simp) hs disjoint
  have terminal (vs : List α) : finish x vs a b (fun _ _ => 1) = free x vs := by
    funext u
    simp [finish]
  simp only [List.append_nil,terminal] at e
  rw [← join_dot, ← funext (fun i => funext (scan_left x z fs qs a b l hl hab hq i))]
  exact e

end Benzenoid.Matching

import StripDefs

/-!
The marker in each wing is private vertex 5. It has at least three
neighbours, each with at least three neighbours. No other vertex does.
This property is preserved by any injective adjacency-preserving map.
The two markers have opposite relative gate orientations in the first
graph and equal orientations in the second.
-/

namespace Benzenoid.Infinite
namespace Marker

variable {n : ℕ}

private def Three {α : Type} (P : α → Prop) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P a ∧ P b ∧ P c

private theorem Three.map {α : Type} {P Q : α → Prop} (p : α ≃ α)
    (h : ∀ a, P a → Q (p a)) (t : Three P) : Three Q := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := t
  exact ⟨p a, p b, p c, p.injective.ne hab, p.injective.ne hac, p.injective.ne hbc,
    h a ha, h b hb, h c hc⟩

private theorem Three.exclude {α : Type} {P : α → Prop} (d e : α)
    (h : ∀ a, P a → a = d ∨ a = e) (t : Three P) : False := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := t
  rcases h a ha with rfl | rfl <;> rcases h b hb with h' | h' <;>
    rcases h c hc with h'' | h'' <;> grind

private def Cubic (f : Bool) (x : V n) : Prop := Three (Adj f x)

private def Marked (f : Bool) (x : V n) : Prop :=
  Three (fun y => Adj f x y ∧ Cubic f y)

private theorem transport (p : V n ≃ V n)
    (ha : ∀ x y, Adj false x y ↔ Adj true (p x) (p y))
    {x : V n} (h : Marked false x) : Marked true (p x) := by
  apply Three.map p _ h
  rintro y ⟨hxy,hy⟩
  exact ⟨(ha x y).mp hxy, Three.map p (fun z hz => (ha y z).mp hz) hy⟩

/-- An upper bound on the cubic indices, including the two gates. -/
private def candidate (i : Fin 22) : Bool :=
  [1,2,5,6,7,9,10,12,20,21].contains i

private def possible : V n → Prop
  | .inl (_,i) => candidate ⟨i.val, by omega⟩ = true
  | .inr (k,_) => k.val % 2 = 0

/-- At each index other than 5, all candidate neighbours occur in
this pair. At a noncandidate, *all* neighbours occur in the pair. -/
private def bounds (i : Fin 22) : Fin 22 × Fin 22 :=
  match i.val with
  | 0 => (1,4)   | 1 => (5,20) | 2 => (6,21)  | 3 => (2,7)
  | 4 => (0,9)   | 6 => (2,5)  | 7 => (3,12)  | 8 => (7,13)
  | 9 => (4,10)  | 10 => (5,9) | 11 => (6,12) | 12 => (7,11)
  | 13 => (8,17) | 14 => (9,18) | 15 => (10,19) | 16 => (12,17)
  | 17 => (13,16) | 18 => (14,19) | 19 => (15,18)
  | _ => (0,0)

private def boundOK (i j : Fin 22) : Bool :=
  !(decide (i.val < 20) &&
    (!candidate i || (decide (i.val ≠ 5) && candidate j))) ||
    (j == (bounds i).1 || j == (bounds i).2)

private theorem wing_bounds (e : Fin 25) :
    boundOK (wingEdge e).1 (wingEdge e).2 = true ∧
    boundOK (wingEdge e).2 (wingEdge e).1 = true := by
  revert e
  decide

private theorem bound_of_ok {i j : Fin 22} (h : boundOK i j = true)
    (hi : i.val < 20)
    (hc : candidate i ≠ true ∨ (i.val ≠ 5 ∧ candidate j = true)) :
    j = (bounds i).1 ∨ j = (bounds i).2 := by
  have ht : (!candidate i || (decide (i.val ≠ 5) && candidate j)) = true := by
    rcases hc with h' | ⟨h',hj⟩ <;> simp_all
  rw [boundOK, decide_eq_true hi, ht] at h
  simpa using h

private def vertex (n : ℕ) (s : Bool) : V n := .inl (s,5)

private def clip (n k : ℕ) : Fin (2*n+1) := ⟨min k (2*n), by omega⟩

/-- All neighbours of an odd rail point are along its rail. A cubic
neighbour of an even point can only be across the rung or in a wing. -/
private def cover (f : Bool) : V n → V n × V n
  | .inl (s,i) =>
    (emb n f s (bounds (ix i)).1, emb n f s (bounds (ix i)).2)
  | .inr (k,b) =>
    if k.val % 2 = 0 then
      let s := decide (k.val ≠ 0)
      (.inr (k,!b), .inl (s,if lane f s b then 2 else 1))
    else (.inr (clip n (k.val-1),b), .inr (clip n (k.val+1),b))

private def covered (f : Bool) (x y : V n) : Prop :=
  (¬possible x ∨ possible y) →
  (∀ s, x ≠ vertex n s) →
  y = (cover f x).1 ∨ y = (cover f x).2

private theorem emb_candidate {f s : Bool} {i : Fin 22}
    (h : possible (emb n f s i)) : candidate i = true := by
  by_cases hi : i.val < 20
  · rw [emb, dif_pos hi] at h
    exact h
  · have : i = 20 ∨ i = 21 := by omega
    rcases this with rfl | rfl <;> decide

private theorem covered_private (f s : Bool) (i j : Fin 22)
    (hi : i.val < 20) (h : boundOK i j = true) :
    covered f (emb n f s i) (emb n f s j) := by
  intro hc hv
  have hc' : candidate i ≠ true ∨ (i.val ≠ 5 ∧ candidate j = true) := by
    rcases hc with h' | h'
    · left
      rw [emb, dif_pos hi] at h'
      exact h'
    · right
      refine ⟨?_,emb_candidate h'⟩
      intro hi'
      apply hv s
      rw [emb, dif_pos hi]
      simp [vertex, hi']
  rw [show emb n f s i = .inl (s,⟨i.val,hi⟩) by rw [emb,dif_pos hi], cover]
  rcases bound_of_ok h hi hc' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem endK_mod (n : ℕ) (s : Bool) : (endK n s).val % 2 = 0 := by
  cases s <;> simp [endK]

private theorem cover_gate (hn : 0 < n) (f s b : Bool) :
    (cover f (gate n f s b)).2 =
      .inl (s, if b then (2 : Fin 20) else 1) := by
  have h : decide ((endK n s).val ≠ 0) = s := by
    cases s <;> simp [endK]
    omega
  have hl : lane f s (lane f s b) = b := by
    unfold lane
    cases b <;> cases flip f s <;> rfl
  simp only [gate, cover, endK_mod, if_true, h, hl]

private def gateOK (i j : Fin 22) : Bool :=
  decide (i.val < 20) || ((i == 20 && j == 1) || (i == 21 && j == 2))

private theorem gate_bounds (e : Fin 25) :
    gateOK (wingEdge e).1 (wingEdge e).2 = true ∧
    gateOK (wingEdge e).2 (wingEdge e).1 = true := by
  revert e
  decide

private theorem covered_wing (hn : 0 < n) (f s : Bool) (i j : Fin 22)
    (hb : boundOK i j = true) (hg : gateOK i j = true) :
    covered f (emb n f s i) (emb n f s j) := by
  by_cases hi : i.val < 20
  · exact covered_private f s i j hi hb
  intro _ _
  right
  simp [gateOK,hi] at hg
  rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (cover_gate hn f s false).symm
  · exact (cover_gate hn f s true).symm

private theorem covered_rung (f : Bool) (k : Fin (2*n+1)) (b : Bool)
    (hk : k.val % 2 = 0) : covered f (.inr (k,b)) (.inr (k,!b)) := by
  intro _ _
  left
  simp only [cover, hk, if_true]

private theorem covered_rail (f : Bool) (k l : Fin (2*n+1)) (b : Bool)
    (hkl : k.val + 1 = l.val ∨ l.val + 1 = k.val) :
    covered f (.inr (k,b)) (.inr (l,b)) := by
  intro hc _
  change (¬ k.val % 2 = 0 ∨ l.val % 2 = 0) at hc
  have hk : k.val % 2 ≠ 0 := by omega
  rw [cover, if_neg hk]
  rcases hkl with h | h
  · right
    have hl : clip n (k.val + 1) = l := by
      apply Fin.ext
      simp only [clip]
      omega
    simp [hl]
  · left
    have hl : clip n (k.val - 1) = l := by
      apply Fin.ext
      simp only [clip]
      omega
    simp [hl]

private theorem covered_adj (hn : 0 < n) {f : Bool} {x y : V n} (ha : Adj f x y) :
    covered f x y := by
  obtain ⟨e,he⟩ := ha
  have h : covered f (ends f e).1 (ends f e).2 ∧
      covered f (ends f e).2 (ends f e).1 := by
    rcases e with ⟨s,i⟩ | k | ⟨k,b⟩
    · exact ⟨covered_wing hn f s _ _ (wing_bounds i).1 (gate_bounds i).1,
        covered_wing hn f s _ _ (wing_bounds i).2 (gate_bounds i).2⟩
    · let j : Fin (2*n+1) := ⟨2*k.val, by omega⟩
      have hj : j.val % 2 = 0 := by simp [j]
      exact ⟨covered_rung f j false hj,covered_rung f j true hj⟩
    · let i : Fin (2*n+1) := ⟨k.val, by omega⟩
      let j : Fin (2*n+1) := ⟨k.val+1, by omega⟩
      exact ⟨covered_rail f i j b (.inl rfl), covered_rail f j i b (.inr rfl)⟩
  rcases he with he | he
  · rw [he] at h
    exact h.1
  · rw [he] at h
    exact h.2

private theorem cubic_possible (hn : 0 < n) {f : Bool} {x : V n} (h : Cubic f x) :
    possible x := by
  by_contra hx
  have hv : ∀ s, x ≠ vertex n s := by
    rintro s rfl
    exact hx rfl
  exact Three.exclude (cover f x).1 (cover f x).2
    (fun _ ha => covered_adj hn ha (.inl hx) hv) h

private theorem marked_only (hn : 0 < n) {f : Bool} {x : V n} (h : Marked f x) :
    ∃ s, x = vertex n s := by
  by_contra hx
  have hv : ∀ s, x ≠ vertex n s := fun s hs => hx ⟨s,hs⟩
  apply Three.exclude (cover f x).1 (cover f x).2 _ h
  rintro y ⟨ha,hc⟩
  exact covered_adj hn ha (.inr (cubic_possible hn hc)) hv

/-- The three witnesses for vertex 5 are 1, 6 and 10. -/
private theorem marked_vertex (n : ℕ) (f s : Bool) : Marked f (vertex n s) := by
  refine ⟨.inl (s,1), .inl (s,6), .inl (s,10), by simp, by simp, by simp,
    ⟨⟨.inl (s,2),.inr rfl⟩,?_⟩, ⟨⟨.inl (s,9),.inl rfl⟩,?_⟩, ⟨⟨.inl (s,10),.inl rfl⟩,?_⟩⟩
  · exact ⟨.inl (s,0), .inl (s,5), gate n f s false, by simp, by simp [gate], by simp [gate],
      ⟨.inl (s,0),.inr rfl⟩, ⟨.inl (s,2),.inl rfl⟩, ⟨.inl (s,3),.inl rfl⟩⟩
  · exact ⟨.inl (s,2), .inl (s,5), .inl (s,11), by simp, by simp, by simp,
      ⟨.inl (s,5),.inr rfl⟩, ⟨.inl (s,9),.inr rfl⟩, ⟨.inl (s,11),.inl rfl⟩⟩
  · exact ⟨.inl (s,5), .inl (s,9), .inl (s,15), by simp, by simp, by simp,
      ⟨.inl (s,10),.inr rfl⟩, ⟨.inl (s,15),.inr rfl⟩, ⟨.inl (s,17),.inl rfl⟩⟩

private theorem separation (f s t : Bool) (hne : s ≠ t) :
    dist f (vertex n s) (vertex n t) = 2*n + (if f then 4 else 5) := by
  have hr : rad 5 = 2 := rfl
  have hp : near 5 = false := rfl
  cases s <;> cases t <;> cases f <;>
    simp [vertex,dist,hr,pref,hp,lane,flip,pen] at hne ⊢ <;> omega

end Marker

open Marker in
/-- No isometry preserving adjacency can identify these two graphs.
The two marked vertices are one step farther apart before the reflection. -/
theorem no_iso {n : ℕ} (hn : 0 < n) (p : V n ≃ V n)
    (ha : ∀ x y, Adj false x y ↔ Adj true (p x) (p y))
    (hd : ∀ x y, dist false x y = dist true (p x) (p y)) : False := by
  obtain ⟨s,hs⟩ := marked_only hn (transport p ha (marked_vertex n false false))
  obtain ⟨t,ht⟩ := marked_only hn (transport p ha (marked_vertex n false true))
  have hst : s ≠ t := by
    rintro rfl
    have := p.injective (hs.trans ht.symm)
    simp [vertex] at this
  have h := hd (vertex n false) (vertex n true)
  rw [hs, ht, separation false false true (by decide), separation true s t hst] at h
  simp at h

end Benzenoid.Infinite

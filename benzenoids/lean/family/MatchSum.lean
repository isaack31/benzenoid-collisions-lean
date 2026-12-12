import MatchWingBase
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
The recursive matching scan computes a sum over subsets of the *edge type*.
Covered vertices carry no monomer weight. Every uncovered vertex contributes
one factor x, and every selected edge contributes one factor z.
-/
namespace Benzenoid.Matching

variable {R A I : Type*} [CommRing R] [DecidableEq A] [DecidableEq I]

def incident (ends : I → A × A) (i : I) : Finset A :=
  {(ends i).1, (ends i).2}

def isMatching (ends : I → A × A) (s : Finset I) : Prop :=
  (∀ i ∈ s, (ends i).1 ≠ (ends i).2) ∧
  (s : Set I).PairwiseDisjoint (incident ends)

instance decMatching (ends : I → A × A) (s : Finset I) :
    Decidable (isMatching ends s) := by
  change Decidable ((∀ i ∈ s, (ends i).1 ≠ (ends i).2) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (incident ends x) (incident ends y))
  infer_instance

def poly [Fintype A] [Fintype I] (x z : R) (ends : I → A × A) : R :=
  ∑ s ∈ (Finset.univ : Finset I).powerset,
    if isMatching ends s then
      z^s.card * x^((Finset.univ : Finset A) \ s.biUnion (incident ends)).card
    else 0

private theorem powerset_sum (s : Finset I) (i : I) (hi : i ∉ s) (F : Finset I → R) :
    ∑ t ∈ (insert i s).powerset, F t =
      (∑ t ∈ s.powerset, F t) + ∑ t ∈ s.powerset, F (insert i t) := by
  rw [Finset.powerset_insert,Finset.sum_union,Finset.sum_image]
  · intro a ha b hb h
    have ha' : i ∉ a := fun hx => hi (Finset.mem_powerset.mp ha hx)
    have hb' : i ∉ b := fun hx => hi (Finset.mem_powerset.mp hb hx)
    simpa [ha',hb'] using congrArg (fun t : Finset I => t.erase i) h
  · rw [Finset.disjoint_left]
    intro t ht hi'
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hi'
    exact hi (Finset.mem_powerset.mp ht (Finset.mem_insert_self _ _))

private theorem free_eq (x : R) (vs u : List A) (hv : vs.Nodup) :
    free x vs u = x^(vs.toFinset \ u.toFinset).card := by
  induction vs with
  | nil => simp [free]
  | cons a vs ih =>
    rw [List.nodup_cons] at hv
    rw [free, List.toFinset_cons, ih hv.2]
    by_cases h : a ∈ u
    · rw [if_pos h, one_mul, Finset.insert_sdiff_of_mem _ (List.mem_toFinset.mpr h)]
    · have h' : a ∉ u.toFinset := by simpa
      have h'' : a ∉ vs.toFinset \ u.toFinset := by simp [hv.1]
      rw [if_neg h,Finset.insert_sdiff_of_notMem _ h', Finset.card_insert_of_notMem h'',
        pow_succ']

private theorem matching_insert (ends : I → A × A) (s : Finset I) (i : I)
    (hi : i ∉ s) (hne : (ends i).1 ≠ (ends i).2) :
    isMatching ends (insert i s) ↔
      isMatching ends s ∧ Disjoint (incident ends i) (s.biUnion (incident ends)) := by
  simp only [isMatching,Finset.coe_insert,Set.pairwiseDisjoint_insert_of_notMem
    (show i ∉ (s : Set I) from hi),Finset.disjoint_biUnion_right,Finset.mem_coe,
    Finset.forall_mem_insert,and_assoc]
  exact and_iff_right hne

private def term (x z : R) (ends : I → A × A) (vs u : Finset A) (s : Finset I) : R :=
  if isMatching ends s ∧ Disjoint u (s.biUnion (incident ends)) then
    z^s.card * x^(vs \ (u ∪ s.biUnion (incident ends))).card
  else 0

private theorem term_insert (x z : R) (ends : I → A × A) (vs u : Finset A)
    (s : Finset I) (i : I) (hi : i ∉ s) (hne : (ends i).1 ≠ (ends i).2) :
    term x z ends vs u (insert i s) =
      if (ends i).1 ∈ u ∨ (ends i).2 ∈ u then 0 else
        z * term x z ends vs (insert (ends i).1 (insert (ends i).2 u)) s := by
  have hud : Disjoint u (incident ends i) ↔
      ¬((ends i).1 ∈ u ∨ (ends i).2 ∈ u) := by
    rw [disjoint_comm]
    simp [incident,not_or]
  have hu : insert (ends i).1 (insert (ends i).2 u) = incident ends i ∪ u := by
    ext a
    simp [incident]
  have hU : u ∪ (incident ends i ∪ s.biUnion (incident ends)) =
      (incident ends i ∪ u) ∪ s.biUnion (incident ends) := by
    rw [← Finset.union_assoc, Finset.union_comm u]
  simp only [term, hu, Finset.biUnion_insert, hU, matching_insert ends s i hi hne,
    Finset.disjoint_union_right,Finset.disjoint_union_left,hud, Finset.card_insert_of_notMem hi,
    pow_succ',mul_assoc]
  split_ifs <;> first | rfl | simp_all

private theorem scan_sum (x z : R) (ends : I → A × A) (is : List I) (vs u : List A)
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hi : is.Nodup) (hv : vs.Nodup) :
    scan z (is.map ends) u (free x vs) =
      ∑ s ∈ is.toFinset.powerset, term x z ends vs.toFinset u.toFinset s := by
  induction is generalizing u with
  | nil =>
    simp [scan,term,isMatching,free_eq x vs u hv]
  | cons i is ih =>
    rw [List.nodup_cons] at hi
    have hi' : i ∉ is.toFinset := by simpa using hi.1
    rw [List.map_cons, List.toFinset_cons, powerset_sum _ _ hi']
    conv_lhs => arg 2; rw [show ends i = ((ends i).1,(ends i).2) by rfl]
    rw [scan, ih _ hi.2, ih _ hi.2]
    congr 1
    have hh : ∀ s ∈ is.toFinset.powerset,
        term x z ends vs.toFinset u.toFinset (insert i s) =
          if (ends i).1 ∈ u ∨ (ends i).2 ∈ u then 0 else
            z * term x z ends vs.toFinset ((ends i).1 :: (ends i).2 :: u).toFinset s := by
      intro s hs
      have hi'' : i ∉ s := fun h => hi' (Finset.mem_powerset.mp hs h)
      rw [term_insert x z ends _ _ _ _ hi'' (hloop i)]
      simp only [List.mem_toFinset, List.toFinset_cons]
    rw [Finset.sum_congr rfl hh]
    split <;> simp_all only [if_true, if_false, Finset.sum_const_zero, Finset.mul_sum]

/-- Every edge and vertex occurs exactly once in the input lists. Their
order plays no role in this canonical sum over disjoint subsets of bonds. -/
theorem scan_poly [Fintype A] [Fintype I] (x z : R) (ends : I → A × A)
    (is : List I) (vs : List A) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hi : is.Nodup) (hi' : ∀ i, i ∈ is) (hv : vs.Nodup) (hv' : ∀ v, v ∈ vs) :
    scan z (is.map ends) [] (free x vs) = poly x z ends := by
  have eis : is.toFinset = Finset.univ := by ext i; simp [hi']
  have evs : vs.toFinset = Finset.univ := by ext v; simp [hv']
  rw [scan_sum x z ends is vs [] hloop hi hv, eis, evs]
  simp [poly,term]

end Benzenoid.Matching

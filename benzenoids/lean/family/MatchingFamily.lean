import MatchIndex
import MatchJoin
import MatchSum

/-!
The four-state transfer computes the actual matching polynomial of the
graph. In particular the difference 16,900 counts edge subsets, without
an assumption about the correctness of a numerical recurrence.
-/
namespace Benzenoid.Matching

open Benzenoid.Infinite Benzenoid.Transfer
variable {R : Type*} [CommRing R] {n : ℕ}

private theorem right_support (f : Bool) (v : V n) (hv : v ∈ vertices (prefixE n f n)) :
    v = out n false ∨ v = out n true ∨ v ∈ prefixP n f n := by
  have hh := mem_prefixE le_rfl _ hv
  rw [mem_prefixP le_rfl]
  rcases v with ⟨s,i⟩|⟨j,b⟩
  · exact .inr (.inr hh)
  · cases b <;> simp [out,endK,Fin.ext_iff] <;> omega

private theorem left_support (f : Bool) (v : V n) (hv : v ∈ vertices (we n f true)) :
    v = out n false ∨ v = out n true ∨ v ∈ wp n f true := by
  rcases mem_we hv with h|⟨b,rfl⟩
  · exact .inr (.inr h)
  · cases b <;> simp [out]

private theorem disjoint_parts (f : Bool) (v : V n) (hv : v ∈ prefixP n f n) :
    v ∉ wp n f true ++ [out n false,out n true] := by
  rw [mem_prefixP le_rfl] at hv
  rw [List.mem_append,mem_wp]
  rcases v with ⟨s,i⟩|⟨j,b⟩
  · change s = false at hv
    simp [out,hv]
  · have ne : j ≠ endK n true := by
      intro h; subst j; simp [endK] at hv
    simp [out,ne]

theorem graph_poly (n : ℕ) (f : Bool) (x z : R) :
    poly x z (@ends n f) = join x z (state x z f true) (strip x z (state x z f false) n) := by
  rw [← scan_poly x z (@ends n f) (allI n) (allV n f) (no_loops f)
    (allI_once n) allI_full (allV_once n f) (allV_full f),all_map,allV]
  have finishR (k : Bool → Bool → R) := scan_strip n x z f n le_rfl k
  have lastcol (b : Bool) : col n (2*n) b = out n b := by simp [col,out,endK]
  simp only [lastcol] at finishR
  apply scan_join _ _ _ _ _ _ _ _ _ _ finishR (scan_we n x z f true) (by simp [out])
    (right_support f) (left_support f) (disjoint_parts f)
  intro v hv
  obtain ⟨i,rfl⟩ := mem_wp.mp hv
  simp [out]

theorem graph_G (n : ℕ) (x z : R) : poly x z (@ends n false) = G x z n := by
  rw [graph_poly]; rfl

theorem graph_H (n : ℕ) (x z : R) : poly x z (@ends n true) = H x z n := by
  rw [graph_poly]; rfl

theorem actual_weighted_gap (n : ℕ) (x z : R) :
    poly x z (@ends n false) - poly x z (@ends n true) =
      z^(2*n) *
        (x*z^5 * (x^10 + 10*x^8*z + 35*x^6*z^2 + 51*x^4*z^3 + 28*x^2*z^4 + 5*z^5))^2 := by
  rw [graph_G,graph_H,weighted_gap]

theorem actual_p05_gap (n : ℕ) (x : R) :
    poly x 1 (@ends n false) - poly x 1 (@ends n true) =
      x^2 * (x^10 + 10*x^8 + 35*x^6 + 51*x^4 + 28*x^2 + 5)^2 := by
  rw [graph_G,graph_H,p05_gap]

def matchingSet (n : ℕ) (f : Bool) : Finset (Finset (E n)) :=
  (Finset.univ : Finset (E n)).powerset.filter (isMatching (@ends n f))

/-- Table 1 convention, with N = 4n+42 and exponent N−2k for a k-edge matching. -/
def P05 (n : ℕ) (f : Bool) (x : R) : R :=
  ∑ s ∈ matchingSet n f, x^(4*n+42-2*s.card)

theorem p05_exponents (n : ℕ) (f : Bool) (x : R) :
    poly x 1 (@ends n f) = P05 n f x := by
  simp only [poly,one_pow,one_mul,← Finset.sum_filter,P05,matchingSet]
  apply Finset.sum_congr rfl
  intro s hs
  have hm := (Finset.mem_filter.mp hs).2
  have hc : ∀ i ∈ s, (incident (@ends n f) i).card = 2 :=
    fun i hi => Finset.card_pair (hm.1 i hi)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_biUnion hm.2,Finset.sum_const_nat hc,Finset.card_univ,order_graph,
    Nat.mul_comm s.card 2]

theorem P05_difference (n : ℕ) (x : R) :
    P05 n false x - P05 n true x =
      x^2 * (x^10 + 10*x^8 + 35*x^6 + 51*x^4 + 28*x^2 + 5)^2 := by
  rw [← p05_exponents,← p05_exponents,actual_p05_gap]

theorem poly_at_one (n : ℕ) (f : Bool) :
    poly (1 : ℤ) 1 (@ends n f) = ((matchingSet n f).card : ℤ) := by
  simp only [poly,one_pow,mul_one,← Finset.sum_filter,matchingSet]
  simp

/-- An equality of cardinalities of sets of matchings. -/
theorem actual_count_gap (n : ℕ) :
    (matchingSet n false).card = (matchingSet n true).card + 16900 := by
  have h := count_gap n
  rw [← graph_G,← graph_H,poly_at_one,poly_at_one] at h
  omega

end Benzenoid.Matching

namespace Benzenoid.Infinite
open Benzenoid.Matching

/-- The two conclusions concern the same explicit pair at every size. -/
theorem family_with_matchings (h : ℕ) (hh : 11 ≤ h) :
    ∃ n : ℕ, 0 < n ∧ (cells n false).length = h ∧ (cells n true).length = h ∧
      Realized n false ∧ Realized n true ∧ ¬ Isomorphic n ∧
      P04 n false = P04 n true ∧ P06 n false = P06 n true ∧ P13 n false = P13 n true ∧
      (matchingSet n false).card = (matchingSet n true).card + 16900 ∧
      ∀ (R : Type) [CommRing R] (x : R),
        P05 n false x - P05 n true x =
        x^2 * (x^10 + 10*x^8 + 35*x^6 + 51*x^4 + 28*x^2 + 5)^2 := by
  obtain ⟨n,hn,a,b,g,h',ne,e₁,e₂,e₃⟩ := every_size h hh
  exact ⟨n,hn,a,b,g,h',ne,e₁,e₂,e₃,actual_count_gap n,fun _ _ => P05_difference n⟩

end Benzenoid.Infinite

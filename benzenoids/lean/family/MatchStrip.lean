import MatchWing
import MatchCell
import Bonds

/-!
Run the matching recursion on the very same vertices used for distances.
The right wing is processed first. At each step two more columns enter
the prefix. The old rung and the two horizontal paths belong to that
step, while the new rung belongs to the next step or to the final join.
-/
namespace Benzenoid.Matching

open Benzenoid.Transfer Benzenoid.Infinite
variable {R : Type*} [CommRing R] {n : ℕ}

def we (n : ℕ) (f s : Bool) : List (V n × V n) :=
  wingEdges.map (Prod.map (emb n f s) (emb n f s))
def wp (n : ℕ) (f s : Bool) : List (V n) := wingPrivate.map (emb n f s)

theorem mem_wp {f s : Bool} {v : V n} :
    v ∈ wp n f s ↔ ∃ i, v = .inl (s,i) := by
  simp only [wp,List.mem_map,wingPrivate_perm.mem_iff]
  constructor
  · rintro ⟨j,h,rfl⟩
    obtain ⟨i,_,rfl⟩ := h
    exact ⟨i,emb_ix n f s i⟩
  · rintro ⟨i,rfl⟩
    exact ⟨ix i,⟨i,List.mem_finRange i,rfl⟩,emb_ix n f s i⟩

private theorem mem_mapped {α β : Type} (g : α → β) (es : List (α × α)) (v : β)
    (h : v ∈ vertices (es.map (Prod.map g g))) : ∃ i, v = g i := by
  induction es with
  | nil => simp [vertices] at h
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp only [List.map_cons,Prod.map_apply,vertices,List.mem_cons] at h
    rcases h with ha|hb|h
    · exact ⟨a,ha⟩
    · exact ⟨b,hb⟩
    · exact ih h

theorem mem_we {f s : Bool} {v : V n} (h : v ∈ vertices (we n f s)) :
    v ∈ wp n f s ∨ ∃ b, v = .inr (endK n s,b) := by
  obtain ⟨j,rfl⟩ := mem_mapped _ _ _ h
  rcases parts j with ⟨i,rfl⟩|⟨b,rfl⟩
  · exact .inl (mem_wp.mpr ⟨i,emb_ix _ _ _ _⟩)
  · exact .inr ⟨lane f s b,emb_gi n f s b⟩

def state (x z : R) (f s : Bool) : State R :=
  if flip f s then swap (wing x z) else wing x z

private theorem scan_local (n : ℕ) (x z : R) (f s : Bool) (k : Bool → Bool → R) :
    scan z (we n f s) [] (finish x (wp n f s) (gate n f s false) (gate n f s true) k) =
      dot (wing x z) k := by
  have inj := emb_injective n f s
  have hp (i : Fin 22) (u : List (Fin 22)) : emb n f s i ∈ u.map (emb n f s) ↔ i ∈ u := by
    simp [inj.eq_iff]
  have h := scan_map z (emb n f s) inj wingEdges []
    (finish x (wp n f s) (gate n f s false) (gate n f s true) k)
  rw [List.map_nil] at h
  rw [we,h,← scan_wing x z k]
  apply scan_congr
  intro u _
  rw [← emb_gi n f s false,← emb_gi n f s true]
  simp [wp,finish,free_map x _ inj,hp,gi]

theorem scan_we (n : ℕ) (x z : R) (f s : Bool) (k : Bool → Bool → R) :
    scan z (we n f s) [] (finish x (wp n f s)
      (.inr (endK n s,false)) (.inr (endK n s,true)) k) = dot (state x z f s) k := by
  by_cases h : flip f s = true
  · have a := scan_local n x z f s (fun b t => k t b)
    simp only [gate,lane,h,Bool.xor_true,Bool.not_false,Bool.not_true] at a
    unfold finish at a ⊢
    rw [a]; simp only [state,h,if_true,dot,swap]; ring
  · have a := scan_local n x z f s k
    simp only [gate,lane,Bool.eq_false_iff.mpr h,Bool.xor_false] at a
    rw [a,state,if_neg h]

/-- Column i, used only below the proved bound i ≤ 2n. -/
def col (n i : ℕ) (b : Bool) : V n :=
  .inr (⟨min i (2*n),by omega⟩,b)
def chunk (n k : ℕ) : List (V n × V n) :=
  cellEdges (col n (2*k) false) (col n (2*k) true)
    (col n (2*k+1) false) (col n (2*k+1) true)
    (col n (2*k+2) false) (col n (2*k+2) true)
def prefixE (n : ℕ) (f : Bool) : ℕ → List (V n × V n)
  | 0 => we n f false
  | k+1 => prefixE n f k ++ chunk n k
def prefixP (n : ℕ) (f : Bool) : ℕ → List (V n)
  | 0 => wp n f false
  | k+1 => prefixP n f k ++
    [col n (2*k) false, col n (2*k) true, col n (2*k+1) false, col n (2*k+1) true]

theorem mem_prefixP {f : Bool} {k : ℕ} (hk : k ≤ n) (v : V n) :
    v ∈ prefixP n f k ↔
      (match v with | .inl (s,_) => s = false | .inr (j,_) => j.val < 2*k) := by
  induction k with
  | zero =>
    rcases v with ⟨s,i⟩|⟨j,b⟩ <;> simp [prefixP,mem_wp]
  | succ k ih =>
    rw [prefixP, List.mem_append, ih (by omega)]
    rcases v with ⟨s,i⟩|⟨j,b⟩
    · simp [col]
    · cases b <;> simp [col,Fin.ext_iff] <;> omega

private theorem vertices_append {α : Type} (l r : List (α × α)) :
    vertices (l ++ r) = vertices l ++ vertices r := by
  induction l with
  | nil => rfl
  | cons e l ih => rcases e with ⟨a,b⟩; simp [vertices,ih]

theorem mem_prefixE {f : Bool} {k : ℕ} (hk : k ≤ n) (v : V n)
    (hv : v ∈ vertices (prefixE n f k)) :
    (match v with | .inl (s,_) => s = false | .inr (j,_) => j.val ≤ 2*k) := by
  induction k with
  | zero =>
    rw [prefixE] at hv
    rcases mem_we hv with h|⟨b,rfl⟩
    · obtain ⟨i,rfl⟩ := mem_wp.mp h
      rfl
    · simp [endK]
  | succ k ih =>
    rw [prefixE,vertices_append,List.mem_append] at hv
    rcases hv with h|h
    · have h' := ih (by omega) h
      rcases v with ⟨s,i⟩|⟨j,b⟩
      · exact h'
      · simp only at h' ⊢; omega
    · simp only [chunk,cellEdges,vertices,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h|h|h|h|h|h|h|h <;> subst v <;> simp [col] <;> omega

theorem scan_strip (n : ℕ) (x z : R) (f : Bool) (j : ℕ) (hj : j ≤ n) (k : Bool → Bool → R) :
    scan z (prefixE n f j) [] (finish x (prefixP n f j)
      (col n (2*j) false) (col n (2*j) true) k) =
    dot (strip x z (state x z f false) j) k := by
  induction j generalizing k with
  | zero =>
    have hc (b : Bool) : col n (2*0) b = .inr (endK n false,b) := by simp [col,endK]
    rw [prefixE,prefixP,hc,hc,strip,scan_we]
  | succ j ih =>
    rw [prefixE,prefixP,strip,Nat.mul_succ,chunk]
    apply scan_cell _ _ _ _ _ _ _ _ _ _ _ (ih (by omega))
    · simp [col,Fin.ext_iff]; omega
    · intro i hi hv
      have hh := mem_prefixE (by omega) i hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> simp [col] at hh <;> omega
    · intro i hi hv
      rw [mem_prefixP (by omega)] at hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [col] at hv <;> omega

end Benzenoid.Matching

import StripDefs
import Transfer

/-!
A matching is enumerated by processing each edge once. Skipping it is always
allowed. Selecting it occupies both endpoints, which must still be free.
A continuation supplies the weight after processing the last edge.
-/
namespace Benzenoid.Matching

open Benzenoid.Transfer
variable {R α β : Type*} [CommRing R] [DecidableEq α] [DecidableEq β]

def scan (z : R) : List (α × α) → List α → (List α → R) → R
  | [], u, k => k u
  | (a,b) :: es, u, k =>
    scan z es u k +
    if a ∈ u ∨ b ∈ u then 0 else z * scan z es (a :: b :: u) k

def free (x : R) : List α → List α → R
  | [], _ => 1
  | a :: ps, u => (if a ∈ u then 1 else x) * free x ps u

def finish (x : R) (ps : List α) (a b : α) (k : Bool → Bool → R) (u : List α) : R :=
  free x ps u * k (decide (a ∈ u)) (decide (b ∈ u))

def dot (w : State R) (k : Bool → Bool → R) : R :=
  w.free * k false false + w.bottom * k true false +
  w.top * k false true + w.both * k true true

theorem scan_append (z : R) (es fs : List (α × α)) (u : List α) (k : List α → R) :
    scan z (es ++ fs) u k = scan z es u (fun us => scan z fs us k) := by
  induction es generalizing u with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp only [List.cons_append, scan, ih]

theorem scan_map (z : R) (f : α → β) (hf : Function.Injective f)
    (es : List (α × α)) (u : List α) (k : List β → R) :
    scan z (es.map (Prod.map f f)) (u.map f) k =
      scan z es u (fun us => k (us.map f)) := by
  induction es generalizing u with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    have h (c : α) : f c ∈ u.map f ↔ c ∈ u := by simp [hf.eq_iff]
    simp only [List.map_cons, Prod.map_apply, scan, h, ih]
    rw [← List.map_cons, ← List.map_cons, ih]

theorem free_append (x : R) (ps qs u : List α) :
    free x (ps ++ qs) u = free x ps u * free x qs u := by
  induction ps with
  | nil => simp [free]
  | cons a ps ih => simp only [List.cons_append, free, ih, mul_assoc]

theorem free_map (x : R) (f : α → β) (hf : Function.Injective f)
    (ps u : List α) : free x (ps.map f) (u.map f) = free x ps u := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have h : f a ∈ u.map f ↔ a ∈ u := by simp [hf.eq_iff]
    simp only [List.map_cons, free, h, ih]

end Benzenoid.Matching

namespace Benzenoid.Matching
variable {R α : Type*} [CommRing R] [DecidableEq α]

def vertices : List (α × α) → List α
  | [] => []
  | (a,b) :: es => a :: b :: vertices es

theorem scan_lift (z : R) (es : List (α × α)) (u v : List α) (k : List α → R)
    (hv : ∀ a ∈ vertices es, a ∉ v) :
    scan z es (u ++ v) k = scan z es u (fun us => k (us ++ v)) := by
  induction es generalizing u with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp only [vertices, List.mem_cons, forall_eq_or_imp] at hv
    simp only [scan, List.mem_append, hv.1, hv.2.1, or_false, ih _ hv.2.2]
    rw [← List.cons_append, ← List.cons_append, ih _ hv.2.2]

theorem scan_factor (z c : R) (es : List (α × α)) (u v : List α)
    (k l : List α → R) (he : ∀ a ∈ vertices es, a ∈ u ↔ a ∈ v)
    (hk : ∀ w : List α, (∀ a ∈ w, a ∈ vertices es) → k (w ++ u) = c * l (w ++ v)) :
    scan z es u k = c * scan z es v l := by
  induction es generalizing u v with
  | nil => exact hk [] (by simp)
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp only [vertices, List.mem_cons, forall_eq_or_imp] at he
    have hu : scan z es u k = c * scan z es v l := by
      apply ih _ _ he.2.2
      intro w hw
      apply hk
      intro x hx
      simp only [vertices,List.mem_cons]
      exact .inr (.inr (hw x hx))
    have hw : scan z es (a :: b :: u) k = c * scan z es (a :: b :: v) l := by
      apply ih
      · intro x hx
        simp only [List.mem_cons, he.2.2 _ hx]
      · intro w hw
        simpa only [List.append_assoc,List.cons_append,List.nil_append]
          using hk (w ++ [a,b]) (by
            intro x hx
            simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
            simp only [vertices,List.mem_cons]
            rcases hx with h|h|h
            · exact .inr (.inr (hw x h))
            · exact .inl h
            · exact .inr (.inl h))
    simp only [scan, hu, hw, he.1, he.2.1]
    split <;> ring

theorem scan_congr (z : R) (es : List (α × α)) (k l : List α → R)
    (h : ∀ w : List α, (∀ a ∈ w, a ∈ vertices es) → k w = l w) :
    scan z es [] k = scan z es [] l := by
  simpa using scan_factor z 1 es [] [] k l (by simp) (by simpa using h)

theorem free_congr (x : R) (ps u v : List α) (h : ∀ a ∈ ps, a ∈ u ↔ a ∈ v) :
    free x ps u = free x ps v := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at h
    simp only [free,h.1,ih h.2]

end Benzenoid.Matching

namespace Benzenoid.Matching
open Benzenoid.Transfer
variable {R α : Type*} [CommRing R] [DecidableEq α]

def mask (a b : α) (i j : Bool) : List α :=
  (if i then [a] else []) ++ (if j then [b] else [])

omit [DecidableEq α] in
theorem mem_mask (a b x : α) (i j : Bool) :
    x ∈ mask a b i j ↔ (x = a ∧ i = true) ∨ (x = b ∧ j = true) := by
  cases i <;> cases j <;> simp [mask]

/-- Replace a processed component by the occupations of its two interface
vertices. The initial occupied list is disjoint from the component, and
its private vertices are not mentioned again. -/
theorem peel (x z : R) (es fs : List (α × α)) (ps qs u : List α)
    (a b c d : α) (w : State R) (k : Bool → Bool → R)
    (hw : ∀ l, scan z es [] (finish x ps a b l) = dot w l)
    (hu : ∀ v ∈ vertices es ++ ps, v ∉ u)
    (hs : ∀ v ∈ vertices es, v = a ∨ v = b ∨ v ∈ ps)
    (hp : ∀ v ∈ ps, v ∉ vertices fs ++ qs ++ [c,d]) :
    scan z (es ++ fs) u (finish x (ps ++ qs) c d k) =
      dot w (fun i j => scan z fs (mask a b i j ++ u) (finish x qs c d k)) := by
  rw [scan_append, ← hw]
  have hdis : ∀ v ∈ vertices es, v ∉ u :=
    fun v h => hu _ (List.mem_append.mpr (.inl h))
  have hl := scan_lift z es [] u (fun us => scan z fs us (finish x (ps ++ qs) c d k)) hdis
  rw [List.nil_append] at hl
  rw [hl]
  apply scan_congr
  intro t ht
  let m := mask a b (decide (a ∈ t)) (decide (b ∈ t))
  have hm (v : α) (hv : v ∈ vertices fs ++ qs ++ [c,d]) : v ∈ t ↔ v ∈ m := by
    simp only [m,mem_mask,decide_eq_true_eq]
    constructor
    · intro h
      rcases hs v (ht _ h) with h'|h'|h'
      · exact .inl ⟨h',h' ▸ h⟩
      · exact .inr ⟨h',h' ▸ h⟩
      · exact False.elim (hp v h' hv)
    · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩) <;> exact h
  change scan z fs (t ++ u) (finish x (ps ++ qs) c d k) =
    free x ps t * scan z fs (m ++ u) (finish x qs c d k)
  apply scan_factor
  · intro v hv
    have H := hm v (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hv))))
    simp only [List.mem_append,H]
  intro y hy
  have H (v : α) (hv : v ∈ qs ++ [c,d]) :
      v ∈ y ++ (t ++ u) ↔ v ∈ y ++ (m ++ u) := by
    have hh := hm v (by rw [List.append_assoc]; exact List.mem_append.mpr (.inr hv))
    simp only [List.mem_append,hh]
  have Cp : free x ps (y ++ (t ++ u)) = free x ps t := by
    apply free_congr
    intro v hv
    have nv : v ∉ y := fun h =>
      hp _ hv (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (hy _ h)))))
    have nu := hu v (List.mem_append.mpr (.inr hv))
    simp [nv,nu]
  have Cq : free x qs (y ++ (t ++ u)) = free x qs (y ++ (m ++ u)) :=
    free_congr _ _ _ _ (fun v hv => H v (List.mem_append.mpr (.inl hv)))
  unfold finish
  rw [free_append, Cp, Cq, mul_assoc]
  simp only [H c (by simp),H d (by simp)]

end Benzenoid.Matching

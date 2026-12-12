import Polynomials
import Geometry
import Bonds
import Noniso

/-!
The infinite family, including the geometric realization, shortest paths,
and the all-exponent equality. No matching count is used for separation.
-/
namespace Benzenoid.Infinite

/-- Exact, simple graph of all corners and sides of the specified cells.
Every new cell has just one earlier neighbouring cell. The vertex and
edge counts also give the Euler equality for a hole-free polyhex. -/
structure Realized (n : ℕ) (f : Bool) : Prop where
  size : (cells n f).length = n + 10
  distinct : (cells n f).Nodup
  tree : TreeGrowth (cells n f) = true
  connected : Grows (cells n f)
  placement : Function.Injective (@pos n f)
  corners : ∀ p : Cell, (∃ x : V n, pos f x = p) ↔ ∃ c ∈ cells n f, p ∈ ring c
  sides : ∀ x y : V n, Adj f x y ↔ ∃ c ∈ cells n f, OnRing c (pos f x) (pos f y)
  loopless : ∀ e : E n, (ends f e).1 ≠ (ends f e).2
  simple : ∀ e e' : E n, ends f e = ends f e' ∨ ends f e = (ends f e').swap → e = e'
  order : Fintype.card (V n) = 4*n + 42
  bonds : Fintype.card (E n) = 5*n + 51
  euler : Fintype.card (E n) + 1 = Fintype.card (V n) + (cells n f).length
  metric : ∀ x y : V n, Walk f x y (dist f x y) ∧ ∀ l, Walk f x y l → dist f x y ≤ l

theorem order_graph (n : ℕ) : Fintype.card (V n) = 4*n + 42 := by
  simp [V,Fintype.card_sum,Fintype.card_prod]; omega
theorem size_graph (n : ℕ) : Fintype.card (E n) = 5*n + 51 := by
  simp [E,Fintype.card_sum,Fintype.card_prod]; omega

theorem realized {n : ℕ} (hn : 0 < n) (f : Bool) : Realized n f :=
  ⟨cells_length n f, cells_nodup hn f, cells_tree hn f, cells_grows hn f, pos_injective n f,
   pos_image hn f, pos_adj_iff hn f, no_loops f, edge_unique f, order_graph n, size_graph n,
   by rw [size_graph, order_graph, cells_length]; omega, shortest f⟩

def Isomorphic (n : ℕ) : Prop :=
  ∃ p : V n ≃ V n, ∀ x y, Adj false x y ↔ Adj true (p x) (p y)

theorem separated {n : ℕ} (hn : 0 < n) : ¬ Isomorphic n := by
  rintro ⟨p,h⟩
  exact no_iso hn p h (iso_dist p h)

/-- At every positive strip length the pair has identical transmission,
edge-comparison and all-pairs Szeged polynomials but is not isomorphic. -/
theorem infinite_family (n : ℕ) (hn : 0 < n) :
    Realized n false ∧ Realized n true ∧ ¬ Isomorphic n ∧
    P04 n false = P04 n true ∧ P06 n false = P06 n true ∧ P13 n false = P13 n true :=
  ⟨realized hn false,realized hn true,separated hn,same04 n,same06 hn,same13 hn⟩

theorem every_size (h : ℕ) (hh : 11 ≤ h) :
    ∃ n : ℕ, 0 < n ∧ (cells n false).length = h ∧ (cells n true).length = h ∧
      Realized n false ∧ Realized n true ∧ ¬ Isomorphic n ∧
      P04 n false = P04 n true ∧ P06 n false = P06 n true ∧ P13 n false = P13 n true := by
  refine ⟨h-10,by omega,?_,?_,infinite_family _ (by omega)⟩ <;> rw [cells_length] <;> omega

end Benzenoid.Infinite

import Comparisons
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
Polynomials as coefficient functions on all natural exponents. A rank
selects exactly one order of each unordered pair. Doubling a symmetric
coefficient counts all distinct ordered pairs so that pair transport
need not preserve the rank or even commute with transposition.
-/
namespace Benzenoid.Infinite
variable {n : ℕ}

def transmission (f : Bool) (x : V n) : ℕ := ∑ y : V n, dist f x y

def unequal (f : Bool) (x y : V n) : ℕ :=
  ∑ e : E n, if edgeD f x e ≠ edgeD f y e then 1 else 0

def closer (f : Bool) (x y : V n) : ℕ :=
  ∑ v : V n, if dist f x v < dist f y v then 1 else 0

def szeged (f : Bool) (x y : V n) : ℕ := closer f x y * closer f y x

noncomputable def rank (x : V n) := Fintype.equivFin (V n) x

noncomputable def pairCoeff (g : V n → V n → ℕ) (k : ℕ) : ℕ :=
  ∑ p : V n × V n, if rank p.1 < rank p.2 ∧ g p.1 p.2 = k then 1 else 0

def P04 (n : ℕ) (f : Bool) (k : ℕ) : ℕ :=
  ∑ x : V n, if transmission f x = k then 1 else 0

noncomputable def P06 (n : ℕ) (f : Bool) : ℕ → ℕ := pairCoeff (n := n) (unequal f)
noncomputable def P13 (n : ℕ) (f : Bool) : ℕ → ℕ := pairCoeff (n := n) (szeged f)

theorem reindex {α : Type} [Fintype α] (p : α → α) (h : Function.Involutive p)
    (a b : α → ℕ) (e : ∀ i, a i = b (p i)) : (∑ i, a i) = ∑ i, b i := by
  let perm := h.toPerm p
  calc
    _ = ∑ i, b (perm i) := Finset.sum_congr rfl fun i _ => e i
    _ = _ := Equiv.sum_comp perm b

theorem two_orders (g : V n → V n → ℕ) (sym : ∀ x y, g x y = g y x) (k : ℕ) :
    pairCoeff g k + pairCoeff g k =
      ∑ p : V n × V n, if p.1 ≠ p.2 ∧ g p.1 p.2 = k then 1 else 0 := by
  let a (p : V n × V n) : ℕ := if rank p.1 < rank p.2 ∧ g p.1 p.2 = k then 1 else 0
  change (∑ p, a p) + (∑ p, a p) = _
  have reverse : (∑ p : V n × V n, a p.swap) = ∑ p, a p := Equiv.sum_comp (Equiv.prodComm _ _) a
  calc
    _ = (∑ p, a p) + (∑ p : V n × V n, a p.swap) := by rw [reverse]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      rintro ⟨x,y⟩ _
      simp only [a,Prod.swap_prod_mk]
      rw [sym y x]
      rcases lt_trichotomy (rank x) (rank y) with l | e | l
      · have ne : x ≠ y := fun h => l.ne (congrArg rank h)
        simp [l,not_lt.mpr l.le,ne]
      · have eq : x = y := (Fintype.equivFin (V n)).injective e
        simp [eq]
      · have ne : x ≠ y := fun h => l.ne (congrArg rank h.symm)
        simp [l,not_lt.mpr l.le,ne]

theorem same_pair (hn : 0 < n) (a b : V n → V n → ℕ)
    (sa : ∀ i j, a i j = a j i) (sb : ∀ i j, b i j = b j i)
    (tr : ∀ {t : Bool} {i j : V n}, 0 < n → Good t i j → a i j = b (mv t i) (mv t j)) :
    pairCoeff a = pairCoeff b := by
  funext k
  have eq : pairCoeff a k + pairCoeff a k = pairCoeff b k + pairCoeff b k := by
    rw [two_orders a sa, two_orders b sb]
    apply reindex mpair mpair_inv
    rintro ⟨i,j⟩
    have hij := tr hn (choice_good i j)
    have inj : Function.Injective (@mv n (chooseSide i j)) :=
      (show Function.Involutive _ from mv_inv (chooseSide i j)).injective
    simp only [mpair,hij,ne_eq,inj.eq_iff]
  omega

theorem same04 (n : ℕ) : P04 n false = P04 n true := by
  funext k
  let p (x : V n) := mv (chooseSide x x) x
  have hp : Function.Involutive p := by
    intro x; simp only [p,choice_move,mv_inv]
  apply reindex p hp
  intro x
  have hx : ¬ Inside (chooseSide x x) x := by
    rcases x with ⟨s,i⟩|⟨k,b⟩ <;> simp [Inside,chooseSide]
  have tr : transmission false x = transmission true (p x) :=
    reindex (mv (chooseSide x x)) (mv_inv _) _ _ fun y => move_dist _ x y (.inl hx)
  rw [tr]

theorem same06 (hn : 0 < n) : P06 n false = P06 n true := by
  have sym (f : Bool) (x y : V n) : unequal f x y = unequal f y x := by
    unfold unequal
    apply Finset.sum_congr rfl; intro e _
    simp only [ne_comm]
  apply same_pair hn _ _ (sym false) (sym true)
  intro t x y h good
  apply reindex (me t) (me_inv t)
  intro e; simp only [move_ne h good e]

theorem closer_move (hn : 0 < n) {t : Bool} {x y : V n} (h : Good t x y) :
    closer false x y = closer true (mv t x) (mv t y) := by
  apply reindex (mv t) (mv_inv t)
  intro w; simp only [move_lt hn h w]

theorem same13 (hn : 0 < n) : P13 n false = P13 n true := by
  have sym (f : Bool) (x y : V n) : szeged f x y = szeged f y x := Nat.mul_comm _ _
  apply same_pair hn _ _ (sym false) (sym true)
  intro t x y h good
  unfold szeged
  rw [closer_move h good,closer_move h good.symm]

end Benzenoid.Infinite

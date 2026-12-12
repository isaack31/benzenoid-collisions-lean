import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
The strip runs from column 0 (right) to 2n (left). Every even column
has a vertical edge. The Boolean lane is false at the bottom. Each wing
owns its twenty private vertices and its twenty-five non-gate edges.
The left attachment is a half-turn. The right one is reflected iff f.
-/
namespace Benzenoid.Infinite

abbrev V (n : ℕ) := (Bool × Fin 20) ⊕ (Fin (2*n+1) × Bool)
abbrev E (n : ℕ) := (Bool × Fin 25) ⊕ Fin (n+1) ⊕ (Fin (2*n) × Bool)

def flip (f s : Bool) : Bool := if s then true else f
def lane (f s b : Bool) : Bool := b ^^ flip f s
def endK (n : ℕ) (s : Bool) : Fin (2*n+1) := ⟨if s then 2*n else 0, by split <;> omega⟩
def gate (n : ℕ) (f s b : Bool) : V n := .inr (endK n s, lane f s b)
def emb (n : ℕ) (f s : Bool) (i : Fin 22) : V n :=
  if hi : i.val < 20 then .inl (s, ⟨i.val,hi⟩) else gate n f s (decide (i.val = 21))
def ix (i : Fin 20) : Fin 22 := ⟨i.val, by omega⟩
def gi (b : Bool) : Fin 22 := if b then 21 else 20

def position (i : Fin 22) : ℤ × ℤ :=
  ([(0, -4), (0, -2), (0, 2), (0, 4), (1, -5), (1, -1), (1, 1), (1, 5), (1, 7), (2, -4), (2, -2), (2, 2), (2, 4), (2, 8), (3, -5), (3, -1), (3, 5), (3, 7), (4, -4), (4, -2), (-1, -1), (-1, 1)] : List (ℤ × ℤ))[i.val]'i.isLt

def wingEdge (i : Fin 25) : Fin 22 × Fin 22 :=
  ([(0, 1), (0, 4), (1, 5), (1, 20), (2, 3), (2, 6), (2, 21), (3, 7), (4, 9), (5, 6), (5, 10), (6, 11), (7, 8), (7, 12), (8, 13), (9, 10), (9, 14), (10, 15), (11, 12), (12, 16), (13, 17), (14, 18), (15, 19), (16, 17), (18, 19)] : List (Fin 22 × Fin 22))[i.val]'i.isLt

def ends {n : ℕ} (f : Bool) : E n → V n × V n
  | .inl (s,i) =>
    (emb n f s (wingEdge i).1, emb n f s (wingEdge i).2)
  | .inr (.inl k) =>
    (.inr (⟨2*k.val, by omega⟩,false), .inr (⟨2*k.val, by omega⟩,true))
  | .inr (.inr (k,b)) =>
    (.inr (⟨k.val, by omega⟩,b), .inr (⟨k.val+1, by omega⟩,b))

def Adj {n : ℕ} (f : Bool) (x y : V n) : Prop :=
  ∃ e : E n, ends f e = (x,y) ∨ ends f e = (y,x)

def pen (a b : Bool) : ℕ := if a = b then 0 else 1
def span (a b : ℕ) : ℕ := a - b + (b - a)
def gap (n : ℕ) (s : Bool) (k : ℕ) : ℕ := if s then 2*n-k else k

def rad (i : Fin 20) : ℕ :=
  ([2, 1, 1, 2, 3, 2, 2, 3, 4, 4, 3, 3, 4, 5, 5, 4, 5, 6, 6, 5] : List (ℕ))[i.val]'i.isLt

def near (i : Fin 20) : Bool :=
  ([false, false, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, false, false] : List (Bool))[i.val]'i.isLt

def wd (i j : Fin 22) : ℕ :=
  let rows : List (List ℕ) := [
    [0, 1, 4, 5, 1, 2, 3, 6, 7, 2, 3, 4, 5, 8, 3, 4, 6, 7, 4, 5, 2, 3],
    [1, 0, 3, 4, 2, 1, 2, 5, 6, 3, 2, 3, 4, 7, 4, 3, 5, 6, 5, 4, 1, 2],
    [4, 3, 0, 1, 5, 2, 1, 2, 3, 4, 3, 2, 3, 4, 5, 4, 4, 5, 6, 5, 2, 1],
    [5, 4, 1, 0, 6, 3, 2, 1, 2, 5, 4, 3, 2, 3, 6, 5, 3, 4, 7, 6, 3, 2],
    [1, 2, 5, 6, 0, 3, 4, 7, 8, 1, 2, 5, 6, 9, 2, 3, 7, 8, 3, 4, 3, 4],
    [2, 1, 2, 3, 3, 0, 1, 4, 5, 2, 1, 2, 3, 6, 3, 2, 4, 5, 4, 3, 2, 3],
    [3, 2, 1, 2, 4, 1, 0, 3, 4, 3, 2, 1, 2, 5, 4, 3, 3, 4, 5, 4, 3, 2],
    [6, 5, 2, 1, 7, 4, 3, 0, 1, 6, 5, 2, 1, 2, 7, 6, 2, 3, 8, 7, 4, 3],
    [7, 6, 3, 2, 8, 5, 4, 1, 0, 7, 6, 3, 2, 1, 8, 7, 3, 2, 9, 8, 5, 4],
    [2, 3, 4, 5, 1, 2, 3, 6, 7, 0, 1, 4, 5, 8, 1, 2, 6, 7, 2, 3, 4, 5],
    [3, 2, 3, 4, 2, 1, 2, 5, 6, 1, 0, 3, 4, 7, 2, 1, 5, 6, 3, 2, 3, 4],
    [4, 3, 2, 3, 5, 2, 1, 2, 3, 4, 3, 0, 1, 4, 5, 4, 2, 3, 6, 5, 4, 3],
    [5, 4, 3, 2, 6, 3, 2, 1, 2, 5, 4, 1, 0, 3, 6, 5, 1, 2, 7, 6, 5, 4],
    [8, 7, 4, 3, 9, 6, 5, 2, 1, 8, 7, 4, 3, 0, 9, 8, 2, 1, 10, 9, 6, 5],
    [3, 4, 5, 6, 2, 3, 4, 7, 8, 1, 2, 5, 6, 9, 0, 3, 7, 8, 1, 2, 5, 6],
    [4, 3, 4, 5, 3, 2, 3, 6, 7, 2, 1, 4, 5, 8, 3, 0, 6, 7, 2, 1, 4, 5],
    [6, 5, 4, 3, 7, 4, 3, 2, 3, 6, 5, 2, 1, 2, 7, 6, 0, 1, 8, 7, 6, 5],
    [7, 6, 5, 4, 8, 5, 4, 3, 2, 7, 6, 3, 2, 1, 8, 7, 1, 0, 9, 8, 7, 6],
    [4, 5, 6, 7, 3, 4, 5, 8, 9, 2, 3, 6, 7, 10, 1, 2, 8, 9, 0, 1, 6, 7],
    [5, 4, 5, 6, 4, 3, 4, 7, 8, 3, 2, 5, 6, 9, 2, 1, 7, 8, 1, 0, 5, 6],
    [2, 1, 2, 3, 3, 2, 3, 4, 5, 4, 3, 4, 5, 6, 5, 4, 6, 7, 6, 5, 0, 1],
    [3, 2, 1, 2, 4, 3, 2, 3, 4, 5, 4, 3, 4, 5, 6, 5, 5, 6, 7, 6, 1, 0]]
  (rows[i.val]!)[j.val]!

def pref (f s : Bool) (i : Fin 20) : Bool := lane f s (near i)
def railD (k l : ℕ) (b c : Bool) : ℕ :=
  span k l + if b = c then 0 else if k = l ∧ k % 2 = 1 then 3 else 1

/-- A candidate distance. Its shortest-path interpretation is proved separately. -/
def dist {n : ℕ} (f : Bool) : V n → V n → ℕ
  | .inl (s,i), .inl (t,j) =>
    if s = t then wd (ix i) (ix j)
    else rad i + 2*n + rad j + pen (pref f s i) (pref f t j)
  | .inl (s,i), .inr (k,b) => rad i + gap n s k.val + pen (pref f s i) b
  | .inr (k,b), .inl (s,i) => rad i + gap n s k.val + pen (pref f s i) b
  | .inr (k,b), .inr (l,c) => railD k.val l.val b c

end Benzenoid.Infinite

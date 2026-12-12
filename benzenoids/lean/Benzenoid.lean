import Std

/-!
Molecular graphs from axial coordinates, shortest-walk certificates, three
all-pairs descriptors (P04, P06, P13) and an isomorphism invariant.
All arithmetic in the finite certificates is checked by the Lean kernel.
-/
namespace Benzenoid

abbrev Cell := Int × Int
abbrev Bond := Nat × Nat

structure Graph where
  n : Nat
  edges : List Bond
  deriving DecidableEq, Repr

/-- The vertex set is the initial segment [0,n). -/
def Graph.vertices (g : Graph) := List.range g.n

/-- A common embedding of all six corners in an integer-scaled honeycomb.
The centre (x,y) has Cartesian coordinates (2x+y, 3y) in these units. -/
def ring (p : Cell) : List Cell :=
  let x := 2*p.1 + p.2
  let y := 3*p.2
  [(x+1,y+1), (x,y+2), (x-1,y+1), (x-1,y-1), (x,y-2), (x+1,y-1)]

def side (u v : Nat) : Bond := (min u v, max u v)

/-- Identify coincident corners and shared sides. The graph is built entirely
from the cells, not loaded from a supplied adjacency or distance matrix. -/
def molecule (s : List Cell) : Graph :=
  let vs := (s.flatMap ring).eraseDups
  let raw := s.flatMap fun p =>
    let ids := (ring p).map (fun c => vs.idxOf c)
    ids.zipWith side (ids.drop 1 ++ ids.take 1)
  ⟨vs.length, raw.eraseDups⟩

def Graph.incident (g : Graph) (y : Nat) : List Nat :=
  g.edges.flatMap fun e =>
    (if e.2 == y then [e.1] else []) ++ (if e.1 == y then [e.2] else [])

def Graph.adj (g : Graph) (x y : Nat) : Bool := (g.incident y).contains x

theorem adj_iff {g : Graph} {x y : Nat} :
    g.adj x y = true ↔ (x,y) ∈ g.edges ∨ (y,x) ∈ g.edges := by
  rw [Graph.adj, List.contains_iff_mem, Graph.incident, List.mem_flatMap]
  constructor
  · rintro ⟨⟨a,b⟩, h, h'⟩
    simp only [List.mem_append] at h'
    rcases h' with left | right
    · split at left <;> simp_all
    · split at right <;> simp_all
  · rintro (h | h)
    · exact ⟨(x,y), h, by simp⟩
    · exact ⟨(y,x), h, by simp⟩

def Graph.WellFormed (g : Graph) : Prop :=
  g.edges.Nodup ∧ ∀ e ∈ g.edges, e.1 < e.2 ∧ e.2 < g.n

instance (g : Graph) : Decidable g.WellFormed := by
  unfold Graph.WellFormed
  infer_instance

def touches (a b : Cell) : Bool :=
  ([(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)] : List Cell).contains (a.1-b.1,a.2-b.2)

inductive Grows : List Cell → Prop where
  | start (x : Cell) : Grows [x]
  | add {x : Cell} {xs : List Cell} (h : Grows xs)
      (edge : ∃ y ∈ xs, touches x y = true) : Grows (x :: xs)

def checkGrowth : List Cell → Bool
  | [] => false
  | [_] => true
  | x :: y :: ys => (y :: ys).any (touches x) && checkGrowth (y :: ys)

theorem grows {s : List Cell} (h : checkGrowth s = true) : Grows s := by
  induction s with
  | nil => contradiction
  | cons x s ih =>
    cases s with
    | nil => exact .start x
    | cons y ys =>
      rw [checkGrowth, Bool.and_eq_true] at h
      exact .add (ih h.2) (List.any_eq_true.mp h.1)

/-- Connected polyhex with Euler count E + 1 = V + h (no extra bounded face).
The planar interpretation of this combinatorial condition uses Euler's formula. -/
def Shape (h : Nat) (s : List Cell) : Prop :=
  s.length = h ∧ s.Nodup ∧ Grows s ∧ (molecule s).WellFormed ∧
  (molecule s).edges.length + 1 = (molecule s).n + h

/-- A growth order in which every new cell has exactly one earlier neighbour. -/
def TreeGrowth : List Cell → Bool
  | [] => false
  | [_] => true
  | x :: y :: ys => ((y :: ys).countP (touches x) == 1) && TreeGrowth (y :: ys)

inductive Walk (g : Graph) (u : Nat) : Nat → Nat → Prop where
  | start : Walk g u u 0
  | step {v w k} (prev : Walk g u v k) (edge : g.adj v w = true) :
      Walk g u w (k+1)

def Shortest (g : Graph) (u v k : Nat) : Prop :=
  Walk g u v k ∧ ∀ t, Walk g u v t → k ≤ t

abbrev Table := Nat → Nat → Nat
def IsMetric (g : Graph) (d : Table) : Prop :=
  ∀ u ∈ g.vertices, ∀ v ∈ g.vertices, Shortest g u v (d u v)

def Graph.neighbours (g : Graph) (v : Nat) :=
  g.vertices.filter (fun w => g.adj w v)

/-- Unit-edge Lipschitz bounds plus a descending edge at each non-source. -/
def validRow (g : Graph) (u : Nat) (r : Nat → Nat) : Bool :=
  (r u == 0) &&
  (g.edges.all fun e => decide (r e.1 ≤ r e.2 + 1 ∧ r e.2 ≤ r e.1 + 1)) &&
  (g.vertices.all fun v => u == v || (g.neighbours v).any fun w => r w + 1 == r v)

def valid (g : Graph) (d : Table) : Bool :=
  g.vertices.all fun u => validRow g u (d u)

theorem metric_of_valid {g : Graph} {d : Table} (ok : valid g d = true) :
    IsMetric g d := by
  intro u hu
  have row := List.all_eq_true.mp ok u hu
  simp only [validRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true, Graph.neighbours,
    List.mem_filter] at row
  obtain ⟨⟨root, edges⟩, down⟩ := row
  have path (k : Nat) : ∀ v ∈ g.vertices, d u v = k → Walk g u v k := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro v hv h
      rcases down v hv with s | ⟨w, ⟨hw, adj⟩, e⟩
      · subst v
        rw [← h, root]
        exact .start
      · rw [← h, ← e]
        exact .step (ih (d u w) (by omega) w hw rfl) adj
  intro v hv
  refine ⟨path _ v hv rfl, ?_⟩
  intro t walk
  clear hv
  induction walk with
  | start => exact Nat.le_of_eq root
  | @step a b k _ adj ih =>
    rw [adj_iff] at adj
    have le : d u b ≤ d u a + 1 := by
      rcases adj with h | h
      · exact (edges (a,b) h).2
      · exact (edges (b,a) h).1
    omega

/-- The three formal polynomials are represented by their lists of exponents,
one entry per monomial with coefficient one, retaining repetitions. -/
def p04 (g : Graph) (d : Table) : List Nat :=
  g.vertices.map fun u => (g.vertices.map (d u)).sum

/-- Rows enumerate each unordered pair once, with its larger index first. -/
def pairRows (f : Nat → Nat → Nat) (rows : List Nat) : List Nat :=
  rows.flatMap fun u => (List.range u).map (f u)

theorem appendRows {f : Nat → Nat → Nat} {xs ys a b : List Nat}
    (l : pairRows f xs = a) (r : pairRows f ys = b) :
    pairRows f (xs ++ ys) = a ++ b := by
  rw [← l, ← r]
  exact List.flatMap_append

def edgeDist (r : Nat → Nat) (e : Bond) := min (r e.1) (r e.2)

def score06 (g : Graph) (d : Table) (u v : Nat) :=
  g.edges.countP fun e => edgeDist (d u) e != edgeDist (d v) e

def p06 (g : Graph) (d : Table) : List Nat :=
  pairRows (score06 g d) g.vertices

def closer (g : Graph) (d : Table) (u v : Nat) : Nat :=
  g.vertices.countP fun w => decide (d u w < d v w)

def score13 (g : Graph) (d : Table) (u v : Nat) :=
  closer g d u v * closer g d v u

def p13 (g : Graph) (d : Table) : List Nat :=
  pairRows (score13 g d) g.vertices

def CoeffEq (a b : List Nat) : Prop := ∀ k : Nat, a.count k = b.count k

def SameThree (g h : Graph) (d e : Table) : Prop :=
  CoeffEq (p04 g d) (p04 h e) ∧ CoeffEq (p06 g d) (p06 h e) ∧
  CoeffEq (p13 g d) (p13 h e)

/-- A fixed number of radix passes is enough for our certificates. Only
permutation preservation is needed. There is no assumed bound on exponents. -/
def passes (a : List Nat) : Nat → List Nat
  | 0 => a
  | k+1 =>
    let t := passes a k
    t.filter (fun x => x.testBit k) ++ t.filter (fun x => !x.testBit k)

theorem rearrange (a : List Nat) (k : Nat) : (passes a k).Perm a := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    exact (List.filter_append_perm (fun x : Nat => x.testBit k) (passes a k)).trans ih

theorem coeff_of_ordered {a b : List Nat} (h : passes a 10 = passes b 10) :
    CoeffEq a b := by
  intro k
  rw [← (rearrange a 10).count_eq, ← (rearrange b 10).count_eq, h]

/-- A bijection of the two finite vertex sets preserving and reflecting adjacency.
Values of f outside the vertex set are immaterial. -/
def Isomorphic (g h : Graph) : Prop :=
  ∃ f : Nat → Nat, (g.vertices.map f).Perm h.vertices ∧
    ∀ x ∈ g.vertices, ∀ y ∈ g.vertices, g.adj x y = h.adj (f x) (f y)

/-- Number of unrestricted walks with k steps starting at x. -/
def walks (g : Graph) : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, x => (g.vertices.map (fun y => if g.adj x y then walks g k y else 0)).sum

theorem sum_perm {a b : List Nat} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem iso_walks {g h : Graph} (iso : Isomorphic g h) (k : Nat) :
    (g.vertices.map (walks g k)).Perm (h.vertices.map (walks h k)) := by
  obtain ⟨f, perm, edges⟩ := iso
  have eq (m : Nat) : ∀ x ∈ g.vertices, walks g m x = walks h m (f x) := by
    induction m with
    | zero => intro x _; rfl
    | succ k ih =>
      intro x hx
      simp only [walks]
      rw [← sum_perm (perm.map (fun y => if h.adj (f x) y then walks h k y else 0)),
          List.map_map]
      exact congrArg List.sum (List.map_congr_left (by
        intro y hy
        simp only [Function.comp_apply, edges x hx y hy, ih y hy]))
  have q := perm.map (walks h k)
  rw [List.map_map] at q
  exact (List.map_congr_left (eq k)) ▸ q

theorem noniso {g h : Graph} (k m : Nat)
    (left : m ∈ g.vertices.map (walks g k))
    (right : m ∉ h.vertices.map (walks h k)) : ¬ Isomorphic g h :=
  fun iso => right ((iso_walks iso k).mem_iff.mp left)

def Collision (s t : List Cell) : Prop :=
  ¬ Isomorphic (molecule s) (molecule t) ∧
  ∃ d e, IsMetric (molecule s) d ∧ IsMetric (molecule t) e ∧
    SameThree (molecule s) (molecule t) d e

end Benzenoid

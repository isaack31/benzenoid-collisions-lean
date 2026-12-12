import StripDefs
import Benzenoid

/-!
Coordinate realization of the strip and its two wings. A cell has axial
coordinates (x,y), with centre (2x+y,3y) in the units of Benzenoid.ring.
The vertices of the abstract graph are mapped bijectively to the corners,
and both inclusions of the undirected edge sets are proved below.
-/
namespace Benzenoid.Infinite

private def wingCells : List Cell := [(0,2),(0,1),(2,-1),(1,-1),(0,0)]

private def place (n : ℕ) (f s : Bool) (p : Cell) : Cell :=
  if s then (-(n:ℤ)-1-p.1, -p.2)
  else if f then (p.1+p.2, -p.2) else p

private def strip : ℕ → List Cell
  | 0 => []
  | n+1 => (-(n:ℤ)-1,0) :: strip n

/-- The order is reversed growth order, as in Benzenoid.TreeGrowth. -/
def cells (n : ℕ) (f : Bool) : List Cell :=
  wingCells.map (place n f false) ++ (wingCells.map (place n f true) ++ strip n)

private theorem strip_len (n : ℕ) : (strip n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [strip, ih]

theorem cells_length (n : ℕ) (f : Bool) : (cells n f).length = n + 10 := by
  simp [cells, strip_len, wingCells]

private theorem strip_mem {p : Cell} {n : ℕ} :
    p ∈ strip n ↔ p.2 = 0 ∧ -(n:ℤ) ≤ p.1 ∧ p.1 < 0 := by
  rcases p with ⟨x,y⟩
  induction n with
  | zero => simp [strip]
  | succ n ih =>
    rw [strip, List.mem_cons, ih]
    simp only [Prod.mk.injEq]
    omega

private theorem touch_bound {p q : Cell} (h : touches p q = true) :
    2*p.1+p.2 ≤ 2*q.1+q.2+2 ∧ 2*q.1+q.2 ≤ 2*p.1+p.2+2 := by
  simp [touches] at h
  omega

private theorem touch_count {L : List Cell} {p a : Cell} (nd : L.Nodup)
    (ma : a ∈ L) (only : ∀ q ∈ L, touches p q = true → q = a) :
    L.countP (touches p) = [a].countP (touches p) := by
  rw [List.countP_singleton]
  split
  next ok =>
    letI : BEq Cell := instBEqOfDecidableEq
    rw [← List.count_eq_one_of_mem nd ma, List.count_eq_countP]
    apply List.countP_congr
    intro q mq
    rw [beq_iff_eq]
    exact ⟨only q mq, fun e => e.symm ▸ ok⟩
  next no =>
    apply List.countP_eq_zero.mpr
    intro q mq h
    exact no ((only q mq h) ▸ h)

private theorem tree_cons {x : Cell} {L : List Cell} (hne : L ≠ []) :
    TreeGrowth (x :: L) = true ↔ L.countP (touches x) = 1 ∧ TreeGrowth L = true := by
  cases L with
  | nil => contradiction
  | cons y ys => simp [TreeGrowth]

private theorem strip_ok {n : ℕ} (hn : 0 < n) :
    (strip n).Nodup ∧ TreeGrowth (strip n) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide +kernel
    | succ k =>
      obtain ⟨nd,tree⟩ := ih (by omega)
      have ne : strip (k+1) ≠ [] := by simp [strip]
      let z : Cell := (-(k:ℤ)-1, 0)
      let w : Cell := (-((k+1:ℕ):ℤ)-1, 0)
      have mz : z ∈ strip (k+1) := by rw [strip]; exact List.mem_cons_self
      have adj : touches w z = true := by simp [touches,w,z]
      have disj : w ∉ strip (k+1) := by rw [strip_mem]; simp [w]; omega
      change (w :: strip (k+1)).Nodup ∧ TreeGrowth (w :: strip (k+1)) = true
      refine ⟨List.nodup_cons.mpr ⟨disj,nd⟩, (tree_cons ne).mpr ⟨?_,tree⟩⟩
      rw [touch_count nd mz, List.countP_singleton, if_pos adj]
      intro q mq edge
      obtain ⟨y,lo,hi⟩ := strip_mem.mp mq
      have bound := touch_bound edge
      simp only [w] at bound
      exact Prod.ext (by simp only [z]; omega) y

private theorem place_inj (n : ℕ) (f s : Bool) : Function.Injective (place n f s) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  cases s <;> cases f <;> simp [place] at h ⊢ <;> omega

private theorem place_touch (n : ℕ) (f s : Bool) (x y : Cell) :
    touches (place n f s x) (place n f s y) = true ↔ touches x y = true := by
  cases s <;> cases f <;> simp [place,touches] <;> omega

private theorem place_tree (n : ℕ) (f s : Bool) (L : List Cell)
    (h : TreeGrowth L = true) : TreeGrowth (L.map (place n f s)) = true := by
  induction L with
  | nil => exact h
  | cons p L ih =>
    by_cases ne : L = []
    · subst L; rfl
    obtain ⟨count,tree⟩ := (tree_cons ne).mp h
    rw [List.map_cons, tree_cons (by simp [ne]), List.countP_map]
    refine ⟨?_, ih tree⟩
    rw [← count]
    exact List.countP_congr (fun q _ => place_touch n f s p q)

/-- Graft a wing in place of its single exterior neighbour. -/
private theorem graft_tree {extra base : List Cell} {a : Cell}
    (nd : base.Nodup) (ma : a ∈ base) (tree : TreeGrowth base = true)
    (alone : TreeGrowth (extra ++ [a]) = true)
    (contacts : ∀ p ∈ extra, ∀ q ∈ base, touches p q = true → q = a) :
    TreeGrowth (extra ++ base) = true := by
  induction extra with
  | nil => exact tree
  | cons x L ih =>
    rw [List.cons_append, tree_cons (by simp)] at alone
    have ne : L ++ base ≠ [] := by
      intro e
      have hm : a ∈ L ++ base := List.mem_append.mpr (Or.inr ma)
      simp [e] at hm
    rw [List.cons_append, tree_cons ne, List.countP_append,
      touch_count nd ma (contacts x List.mem_cons_self), ← List.countP_append]
    exact ⟨alone.1, ih alone.2 (fun p hp => contacts p (by simp [hp]))⟩

private theorem graft_ok {base : List Cell} {n : ℕ} {f s : Bool}
    (hb : base.Nodup ∧ TreeGrowth base = true)
    (ma : place n f s (-1,0) ∈ base)
    (sep : ∀ p ∈ wingCells.map (place n f s), ∀ q ∈ base, p ≠ q)
    (contacts : ∀ p ∈ wingCells.map (place n f s), ∀ q ∈ base,
      touches p q = true → q = place n f s (-1,0)) :
    ((wingCells.map (place n f s)) ++ base).Nodup ∧
     TreeGrowth ((wingCells.map (place n f s)) ++ base) = true := by
  have nd : wingCells.Nodup := by decide +kernel
  refine ⟨List.nodup_append.mpr ⟨nd.map (place_inj n f s),hb.1,sep⟩,
    graft_tree hb.1 ma hb.2 ?_ contacts⟩
  have h : TreeGrowth (wingCells ++ [(-1,0)]) = true := by decide +kernel
  simpa only [List.map_append, List.map_singleton] using place_tree n f s _ h

private theorem wing_lo {n : ℕ} {f : Bool} {p : Cell}
    (m : p ∈ wingCells.map (place n f false)) : 0 ≤ 2*p.1+p.2 := by
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
  have hx : ∀ x ∈ wingCells, 0 ≤ 2*x.1+x.2 := by decide +kernel
  have := hx p h
  cases f <;> simp [place] <;> omega

private theorem wing_hi {n : ℕ} {f : Bool} {p : Cell}
    (m : p ∈ wingCells.map (place n f true)) : 2*p.1+p.2 ≤ -2*(n:ℤ)-2 := by
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
  have hx : ∀ x ∈ wingCells, 0 ≤ 2*x.1+x.2 := by decide +kernel
  have := hx p h
  simp [place]
  omega

private theorem cells_ok {n : ℕ} (hn : 0 < n) (f : Bool) :
    (cells n f).Nodup ∧ TreeGrowth (cells n f) = true := by
  have left := graft_ok (n:=n) (f:=f) (s:=true) (strip_ok hn)
    (by rw [strip_mem]; simp [place]; omega)
    (by
      intro p hp q hq e
      have h := wing_hi hp
      have := strip_mem.mp hq
      subst q
      omega)
    (by
      intro p hp q hq edge
      have h := wing_hi hp
      have := strip_mem.mp hq
      have bd := touch_bound edge
      apply Prod.ext <;> simp [place] <;> omega)
  apply graft_ok left
  · apply List.mem_append.mpr
    right
    rw [strip_mem]
    cases f <;> simp [place] <;> omega
  · intro p hp q hq e
    have a := wing_lo hp
    subst q
    rcases List.mem_append.mp hq with h | h
    · have := wing_hi h; omega
    · have := strip_mem.mp h; omega
  · intro p hp q hq edge
    have a := wing_lo hp
    have bd := touch_bound edge
    rcases List.mem_append.mp hq with h | h
    · have := wing_hi h; omega
    · have := strip_mem.mp h
      cases f <;> apply Prod.ext <;> simp [place] <;> omega

theorem cells_nodup {n : ℕ} (hn : 0 < n) (f : Bool) : (cells n f).Nodup :=
  (cells_ok hn f).1

theorem cells_tree {n : ℕ} (hn : 0 < n) (f : Bool) : TreeGrowth (cells n f) = true :=
  (cells_ok hn f).2

/-- Explicit axial coordinates of the two wings and the intervening strip.
The right wing is reflected precisely when f is true. -/
theorem mem_cells_iff {n : ℕ} {f : Bool} {p : Cell} :
    p ∈ cells n f ↔
      (∃ q ∈ ([(0,2),(0,1),(2,-1),(1,-1),(0,0)] : List Cell),
        (if f then (q.1+q.2,-q.2) else q) = p) ∨
      (∃ q ∈ ([(0,2),(0,1),(2,-1),(1,-1),(0,0)] : List Cell),
        (-(n:ℤ)-1-q.1,-q.2) = p) ∨
      (∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ p = (-(j:ℤ),0)) := by
  simp only [cells,List.mem_append,List.mem_map,wingCells,place,
    Bool.false_eq_true,if_false,if_true,strip_mem]
  apply or_congr_right
  apply or_congr_right
  constructor
  · intro h
    exact ⟨(-p.1).toNat,by omega,by omega,Prod.ext (by simp; omega) h.1⟩
  · rintro ⟨j,hj,hk,rfl⟩
    simp
    omega

private theorem tree_grows {L : List Cell} (h : TreeGrowth L = true) : Grows L := by
  induction L with
  | nil => contradiction
  | cons p L ih =>
    cases L with
    | nil => exact .start p
    | cons q qs =>
      obtain ⟨hc,ht⟩ := (tree_cons (by simp)).mp h
      exact .add (ih ht) (List.countP_pos_iff.mp (by omega))

theorem cells_grows {n : ℕ} (hn : 0 < n) (f : Bool) : Grows (cells n f) :=
  tree_grows (cells_tree hn f)

/-- Placement of a corner, as opposed to a cell centre. -/
private def transport (n : ℕ) (f s : Bool) (x : Cell) : Cell :=
  (if s then -2*(n:ℤ)-2-x.1 else x.1, if flip f s then -x.2 else x.2)

private def railPoint (k : ℕ) (b : Bool) : Cell :=
  (-1-(k:ℤ), if b then 1+((k%2:ℕ):ℤ) else -1-((k%2:ℕ):ℤ))

/-- The two lanes meet the wing gates at columns 0 and 2n. -/
def pos {n : ℕ} (f : Bool) : V n → Cell
  | .inl (s,i) => transport n f s (position (ix i))
  | .inr (k,b) => railPoint k.val b

private theorem local_nonneg : ∀ i : Fin 20, 0 ≤ (position (ix i)).1 := by
  decide +kernel

private theorem local_inj : ∀ i j : Fin 20, position (ix i) = position (ix j) → i = j := by
  decide +kernel

private theorem transport_inj (n : ℕ) (f s : Bool) : Function.Injective (transport n f s) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  cases s <;> cases f <;> simp [transport, flip] at h ⊢ <;> omega

private theorem private_rail_ne (n : ℕ) (f s b : Bool) (i : Fin 20) (k : Fin (2*n+1)) :
    transport n f s (position (ix i)) ≠ railPoint k.val b := by
  intro e
  have z := local_nonneg i
  have h := congrArg Prod.fst e
  cases s <;> simp [transport,railPoint] at h <;> omega

theorem pos_injective (n : ℕ) (f : Bool) : Function.Injective (@pos n f) := by
  rintro (⟨s,i⟩|⟨k,b⟩) (⟨t,j⟩|⟨l,c⟩) h
  · have st : s = t := by
      have hi := local_nonneg i
      have hj := local_nonneg j
      have x := congrArg Prod.fst h
      cases s <;> cases t <;> simp [pos, transport] at x ⊢ <;> omega
    subst t
    have e : i = j := local_inj i j (transport_inj n f s h)
    subst j
    rfl
  · exact (private_rail_ne n f s c i l h).elim
  · exact (private_rail_ne n f t b j k h.symm).elim
  · have e := congrArg Prod.fst h
    have kl : k = l := by
      simp [pos, railPoint] at e
      exact Fin.ext (by omega)
    subst l
    cases b <;> cases c <;> simp [pos,railPoint] at h ⊢ <;> omega

private theorem pos_emb (n : ℕ) (f s : Bool) (i : Fin 22) :
    pos f (emb n f s i) = transport n f s (position i) := by
  by_cases h : i.val < 20
  · rw [emb, dif_pos h]; rfl
  have hi : i = 20 ∨ i = 21 := by omega
  rcases hi with rfl | rfl <;> cases f <;> cases s <;>
    simp [emb,gate,endK,lane,flip,pos,railPoint,transport,position] <;> omega

/-- Undirected side of a face, including the closing edge of its boundary. -/
def OnRing (p x y : Cell) : Prop :=
  let oriented := (ring p).zip ((ring p).drop 1 ++ (ring p).take 1)
  (x,y) ∈ oriented ∨ (y,x) ∈ oriented

private instance decOnRing (p x y : Cell) : Decidable (OnRing p x y) := by
  unfold OnRing
  infer_instance

private theorem onRing_symm {p x y : Cell} (h : OnRing p x y) : OnRing p y x := h.symm

/-- Translate a face to the origin before applying a lattice symmetry. -/
private def delta (p x : Cell) : Cell :=
  (x.1-(2*p.1+p.2),x.2-3*p.2)

private theorem normalize (p x y : Cell) :
    OnRing p x y ↔ OnRing (0,0) (delta p x) (delta p y) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  simp [OnRing,ring,delta,List.zip]
  all_goals repeat' first | apply or_congr | apply and_congr | omega

private def reflect (f s : Bool) (x : Cell) : Cell :=
  (if s then -x.1 else x.1, if flip f s then -x.2 else x.2)
private theorem reflected {x y : Cell} (f s : Bool) (h : OnRing (0,0) x y) :
    OnRing (0,0) (reflect f s x) (reflect f s y) := by
  simp [OnRing,ring,List.zip] at h
  rcases h with (h|h|h|h|h|h) | (h|h|h|h|h|h)
  all_goals rcases h with ⟨rfl,rfl⟩
  all_goals cases s <;> cases f <;> decide +kernel

private theorem delta_transport (n : ℕ) (f s : Bool) (p x : Cell) :
    delta (place n f s p) (transport n f s x) = reflect f s (delta p x) := by
  cases s <;> cases f <;> simp [delta, place, transport, reflect, flip] <;> omega

private theorem transport_side (n : ℕ) (f s : Bool) {p x y : Cell}
    (h : OnRing p x y) :
    OnRing (place n f s p) (transport n f s x) (transport n f s y) := by
  rw [normalize, delta_transport, delta_transport]
  exact reflected f s ((normalize p x y).mp h)

private theorem transport_inv (n : ℕ) (f s : Bool) (x : Cell) :
    transport n f s (transport n f s x) = x := by
  rcases x with ⟨a,b⟩
  cases s <;> cases f <;> simp [transport, flip]

private theorem place_inv (n : ℕ) (f s : Bool) (p : Cell) :
    place n f s (place n f s p) = p := by
  rcases p with ⟨a,b⟩
  cases s <;> cases f <;> simp [place]

/-- The two finite checks cover the 25 private sides and the shared gate. -/
private theorem base_wing_forward : ∀ i : Fin 25, ∃ p ∈ wingCells,
    OnRing p (position (wingEdge i).1) (position (wingEdge i).2) := by
  decide +kernel

private def localMatch (x y : Cell) : Prop :=
  (x = position 20 ∧ y = position 21) ∨
  (x = position 21 ∧ y = position 20) ∨
  ∃ i : Fin 25,
    (x = position (wingEdge i).1 ∧ y = position (wingEdge i).2) ∨
    (x = position (wingEdge i).2 ∧ y = position (wingEdge i).1)

private instance decLocalMatch (x y : Cell) : Decidable (localMatch x y) := by
  unfold localMatch
  infer_instance

private theorem base_wing_backward :
    ∀ p ∈ wingCells, ∀ e ∈ (ring p).zip ((ring p).drop 1 ++ (ring p).take 1),
      localMatch e.1 e.2 := by decide +kernel

private theorem base_match {p x y : Cell} (hp : p ∈ wingCells) (h : OnRing p x y) :
    localMatch x y := by
  rcases h with h | h
  · exact base_wing_backward p hp (x,y) h
  · have hh : localMatch y x := base_wing_backward p hp (y,x) h
    rcases hh with ⟨a,b⟩ | ⟨a,b⟩ | ⟨i,⟨a,b⟩ | ⟨a,b⟩⟩
    · exact .inr (.inl ⟨b,a⟩)
    · exact .inl ⟨b,a⟩
    · exact .inr (.inr ⟨i, .inr ⟨b,a⟩⟩)
    · exact .inr (.inr ⟨i, .inl ⟨b,a⟩⟩)

private theorem stripRing (j : ℕ) :
    ring (-(j:ℤ)-1,0) =
      [railPoint (2*j) true, railPoint (2*j+1) true, railPoint (2*j+2) true,
       railPoint (2*j+2) false, railPoint (2*j+1) false, railPoint (2*j) false] := by
  simp [ring,railPoint]
  omega

private theorem strip_index {n : ℕ} {p : Cell} (hp : p ∈ strip n) :
    ∃ j : ℕ, j < n ∧ p = (-(j:ℤ)-1,0) := by
  obtain ⟨y,hk,hl⟩ := strip_mem.mp hp
  exact ⟨(-p.1-1).toNat, by omega, Prod.ext (by simp; omega) y⟩

private theorem mem_strip_cells {n j : ℕ} (hj : j < n) (f : Bool) :
    (-(j:ℤ)-1,0) ∈ cells n f := by
  apply List.mem_append.mpr
  right
  apply List.mem_append.mpr
  right
  rw [strip_mem]
  simp
  omega

private theorem mem_wing_cells {p : Cell} (hp : p ∈ wingCells) (n : ℕ) (f s : Bool) :
    place n f s p ∈ cells n f := by
  have t := List.mem_map_of_mem (f:=place n f s) hp
  cases s
  · exact List.mem_append.mpr (.inl t)
  · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl t)))

private theorem rail_forward {n : ℕ} (f : Bool) (k : Fin (2*n)) (b : Bool) :
    ∃ p ∈ cells n f, OnRing p (railPoint k.val b) (railPoint (k.val+1) b) := by
  let j := k.val / 2
  have hj : j < n := by unfold j; omega
  refine ⟨_,mem_strip_cells hj f,?_⟩
  have hk : k.val = 2*j ∨ k.val = 2*j+1 := by unfold j; omega
  rcases hk with h | h <;> rw [h] <;> cases b <;> simp [OnRing,stripRing,List.zip]

private theorem rung_forward {n : ℕ} (hn : 0 < n) (f : Bool) (k : Fin (n+1)) :
    ∃ p ∈ cells n f, OnRing p (railPoint (2*k.val) false) (railPoint (2*k.val) true) := by
  by_cases hk : k.val < n
  · exact ⟨_,mem_strip_cells hk f,by simp [OnRing,stripRing,List.zip]⟩
  · have hj : n-1 < n := by omega
    refine ⟨_,mem_strip_cells hj f,?_⟩
    rw [show 2*k.val = 2*(n-1)+2 by omega]
    simp [OnRing,stripRing,List.zip]

private theorem edge_forward {n : ℕ} (hn : 0 < n) (f : Bool) (e : E n) :
    ∃ p ∈ cells n f, OnRing p (pos f (ends f e).1) (pos f (ends f e).2) := by
  rcases e with ⟨s,i⟩ | (k | ⟨k,b⟩)
  · obtain ⟨p,hp,h⟩ := base_wing_forward i
    refine ⟨_,mem_wing_cells hp n f s,?_⟩
    simp only [ends, pos_emb]
    exact transport_side n f s h
  · exact rung_forward hn f k
  · exact rail_forward f k b

/-- An abstract edge projected to the given pair of points, up to orientation. -/
private def Seen (n : ℕ) (f : Bool) (x y : Cell) :=
  ∃ e : E n, (pos f (ends f e).1 = x ∧ pos f (ends f e).2 = y) ∨
              (pos f (ends f e).1 = y ∧ pos f (ends f e).2 = x)

private theorem seen_swap {n : ℕ} {f : Bool} {x y : Cell} (h : Seen n f x y) :
    Seen n f y x := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,he.symm⟩

private theorem seen_rung {n j : ℕ} (f : Bool) (hj : j ≤ n) :
    Seen n f (railPoint (2*j) false) (railPoint (2*j) true) :=
  ⟨.inr (.inl ⟨j,by omega⟩), .inl ⟨rfl,rfl⟩⟩

private theorem seen_rail {n k : ℕ} (f b : Bool) (hk : k < 2*n) :
    Seen n f (railPoint k b) (railPoint (k+1) b) :=
  ⟨.inr (.inr (⟨k,hk⟩,b)), .inl ⟨rfl,rfl⟩⟩

private theorem strip_backward {n : ℕ} {p x y : Cell} (hp : p ∈ strip n) (f : Bool)
    (h : OnRing p x y) : Seen n f x y := by
  obtain ⟨j,hj,rfl⟩ := strip_index hp
  have low := seen_rung (j:=j) (n:=n) f (by omega)
  have high := seen_rung (j:=j+1) (n:=n) f (by omega)
  rw [show 2*(j+1) = 2*j+2 by omega] at high
  have up := seen_rail (n:=n) (k:=2*j) f true (by omega)
  have up' := seen_rail (n:=n) (k:=2*j+1) f true (by omega)
  have down := seen_rail (n:=n) (k:=2*j) f false (by omega)
  have down' := seen_rail (n:=n) (k:=2*j+1) f false (by omega)
  simp [OnRing,stripRing,List.zip] at h
  rcases h with (h|h|h|h|h|h) | (h|h|h|h|h|h) <;>
    rcases h with ⟨rfl,rfl⟩ <;> first | assumption | apply seen_swap; assumption

private theorem seen_gate (n : ℕ) (f s : Bool) :
    Seen n f (transport n f s (position 20)) (transport n f s (position 21)) := by
  have r := seen_rung (n:=n) (j:=0) f (Nat.zero_le n)
  have l := seen_rung (n:=n) (j:=n) f (Nat.le_refl n)
  have lm := seen_swap l
  have rm := seen_swap r
  cases s <;> cases f <;>
    simp [railPoint,position,transport,flip] at r l rm lm ⊢ <;>
    try assumption
  all_goals
    convert lm using 1 <;> simp <;> omega

private theorem seen_local_edge (n : ℕ) (f s : Bool) (i : Fin 25) :
    Seen n f (transport n f s (position (wingEdge i).1))
      (transport n f s (position (wingEdge i).2)) := by
  exact ⟨.inl (s,i), .inl ⟨pos_emb n f s _, pos_emb n f s _⟩⟩

private theorem wing_backward {n : ℕ} {f s : Bool} {p x y : Cell}
    (hp : p ∈ wingCells.map (place n f s)) (h : OnRing p x y) : Seen n f x y := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have h' := transport_side n f s h
  rw [place_inv] at h'
  have matchAB := base_match hq h'
  rw [← transport_inv n f s x, ← transport_inv n f s y]
  rcases matchAB with ⟨a,b⟩ | ⟨a,b⟩ | ⟨i,⟨a,b⟩ | ⟨a,b⟩⟩
  · rw [a,b]; exact seen_gate n f s
  · rw [a,b]; exact seen_swap (seen_gate n f s)
  · rw [a,b]; exact seen_local_edge n f s i
  · rw [a,b]; exact seen_swap (seen_local_edge n f s i)

private theorem edge_backward {n : ℕ} {f : Bool} {p x y : Cell} (hp : p ∈ cells n f)
    (h : OnRing p x y) : Seen n f x y := by
  simp only [cells,List.mem_append] at hp
  rcases hp with hr | hl | hc
  · exact wing_backward hr h
  · exact wing_backward hl h
  · exact strip_backward hc f h

/-- Adjacency is exactly sharing a side of one of the specified hexagons. -/
theorem pos_adj_iff {n : ℕ} (hn : 0 < n) (f : Bool) (u v : V n) :
    Adj f u v ↔ ∃ p ∈ cells n f, OnRing p (pos f u) (pos f v) := by
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨p,hp,ringSide⟩ := edge_forward hn f e
    refine ⟨p,hp,?_⟩
    rcases h with h | h <;> rw [h] at ringSide
    · exact ringSide
    · exact onRing_symm ringSide
  · rintro ⟨p,hp,ringSide⟩
    obtain ⟨e,he⟩ := edge_backward hp ringSide
    have inj := pos_injective n f
    refine ⟨e,?_⟩
    rcases he with ⟨a,b⟩ | ⟨a,b⟩
    · exact .inl (Prod.ext (inj a) (inj b))
    · exact .inr (Prod.ext (inj a) (inj b))

private theorem first_corner {p x y : Cell} (h : OnRing p x y) : x ∈ ring p := by
  simp [OnRing,ring,List.zip] at h
  rcases h with (h|h|h|h|h|h) | (h|h|h|h|h|h) <;>
    rcases h with ⟨rfl,rfl⟩ <;> simp [ring]

private theorem corner_side {p x : Cell} (h : x ∈ ring p) : ∃ y, OnRing p x y := by
  let a := 2*p.1 + p.2
  let b := 3*p.2
  simp [ring] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(a,b+2), by simp [OnRing,ring,List.zip,a,b]⟩
  · exact ⟨(a-1,b+1), by simp [OnRing,ring,List.zip,a,b]⟩
  · exact ⟨(a-1,b-1), by simp [OnRing,ring,List.zip,a,b]⟩
  · exact ⟨(a,b-2), by simp [OnRing,ring,List.zip,a,b]⟩
  · exact ⟨(a+1,b-1), by simp [OnRing,ring,List.zip,a,b]⟩
  · exact ⟨(a+1,b+1), by simp [OnRing,ring,List.zip,a,b]⟩

private theorem wing_incident : ∀ i : Fin 20, ∃ e : Fin 25,
    (wingEdge e).1 = ix i ∨ (wingEdge e).2 = ix i := by decide +kernel

private theorem incident {n : ℕ} (hn : 0 < n) (f : Bool) (v : V n) :
    ∃ e : E n, (ends f e).1 = v ∨ (ends f e).2 = v := by
  rcases v with ⟨s,i⟩ | ⟨k,b⟩
  · obtain ⟨j,h⟩ := wing_incident i
    refine ⟨.inl (s,j),?_⟩
    have hi : emb n f s (ix i) = .inl (s,i) := by
      simp [emb,ix,i.isLt]
    rcases h with first | second
    · exact .inl ((congrArg (emb n f s) first).trans hi)
    · exact .inr ((congrArg (emb n f s) second).trans hi)
  · by_cases hk : k.val < 2*n
    · exact ⟨.inr (.inr (⟨k.val,hk⟩,b)), .inl rfl⟩
    · refine ⟨.inr (.inr (⟨k.val-1,by omega⟩,b)),.inr ?_⟩
      simp only [ends,Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨Fin.ext (by simp; omega), trivial⟩

/-- All corners occur, including the shared gate vertices, and no others. -/
theorem pos_image {n : ℕ} (hn : 0 < n) (f : Bool) (x : Cell) :
    (∃ u : V n, pos f u = x) ↔ ∃ p ∈ cells n f, x ∈ ring p := by
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨e,he⟩ := incident hn f v
    obtain ⟨p,hp,h⟩ := edge_forward hn f e
    refine ⟨p,hp,?_⟩
    rcases he with rfl | rfl
    · exact first_corner h
    · exact first_corner (onRing_symm h)
  · rintro ⟨p,hp,hm⟩
    obtain ⟨y,h⟩ := corner_side hm
    obtain ⟨e,he⟩ := edge_backward hp h
    rcases he with ⟨eq,_⟩ | ⟨_,eq⟩
    · exact ⟨_,eq⟩
    · exact ⟨_,eq⟩

end Benzenoid.Infinite

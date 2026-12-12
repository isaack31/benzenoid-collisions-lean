import Mathlib.Tactic.Ring

/-!
# Four-state transfer for the benzenoid strip

This algebraic certificate derives the four wing polynomials from the local
strip and fork rules, starting at an empty gate. It does not construct the
geometric graphs or prove a bijection with their matchings.

An edge selected in a matching has weight z. A vertex left unmatched has
weight x, charged only once it is no longer on the open gate. Thus x = 1
gives the ordinary matching generating function and z = 1 gives the unsigned
defect polynomial (P05 convention). No inverse is needed in either case.
-/

namespace Benzenoid.Transfer

/-- Gate occupancies in order 00, 10, 01, 11 (bottom bit first). -/
structure State (R : Type*) where
  free : R
  bottom : R
  top : R
  both : R

variable {R : Type*} [CommRing R]

def swap (w : State R) : State R :=
  ⟨w.free, w.top, w.bottom, w.both⟩

def imbalance (w : State R) : R := w.bottom - w.top

/-- A two-edge path from one old endpoint to one new endpoint.
The middle vertex and old endpoint leave the boundary. If the new
endpoint is occupied, the second edge must be selected. -/
def path (x z : R) (oldOcc newOcc : Bool) : R :=
  match oldOcc, newOcc with
  | false, false => x^2 + z
  | false, true  => x*z
  | true,  false => x
  | true,  true  => z

/-- The two paths are independent after deciding whether to take the
old gate edge. Taking it is possible only from 00 and changes 00 to 11.
The new gate edge is deferred. -/
def row (x z : R) (w : State R) (b t : Bool) : R :=
  w.free   * path x z false b * path x z false t +
  w.bottom * path x z true  b * path x z false t +
  w.top    * path x z false b * path x z true  t +
  (w.both + z*w.free) * path x z true b * path x z true t

def step (x z : R) (w : State R) : State R :=
  ⟨row x z w false false, row x z w true false,
   row x z w false true, row x z w true true⟩

def strip (x z : R) (w : State R) : ℕ → State R
  | 0 => w
  | n+1 => step x z (strip x z w n)

/-- Closing requires disjoint occupied masks. For two free endpoints
either take the last edge or charge two unmatched vertices. -/
def join (x z : R) (l r : State R) : R :=
  l.free * ((x^2 + z)*r.free + x*r.bottom + x*r.top + r.both) +
  l.bottom * (x*r.free + r.top) +
  l.top * (x*r.free + r.bottom) + l.both*r.free

theorem step_swap (x z : R) (w : State R) :
    step x z (swap w) = swap (step x z w) := by
  simp only [step, swap, row, path, State.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem step_imbalance (x z : R) (w : State R) :
    imbalance (step x z w) = z^2 * imbalance w := by
  simp only [imbalance, step, row, path]
  ring

theorem strip_swap (x z : R) (w : State R) (n : ℕ) :
    strip x z (swap w) n = swap (strip x z w n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [strip, strip, ih, step_swap]

theorem strip_imbalance (x z : R) (w : State R) (n : ℕ) :
    imbalance (strip x z w n) = z^(2*n) * imbalance w := by
  induction n with
  | zero => simp [strip]
  | succ n ih =>
    rw [strip, step_imbalance, ih, Nat.mul_succ, pow_add]
    ring

theorem join_gap (x z : R) (w r : State R) :
    join x z (swap w) r - join x z (swap w) (swap r) =
      imbalance w * imbalance r := by
  simp only [join, swap, imbalance]
  ring

/-- Arbitrary initial state, arbitrary strip length, arbitrary weights. -/
theorem transfer_gap (x z : R) (w : State R) (n : ℕ) :
    join x z (swap w) (strip x z w n) -
    join x z (swap w) (strip x z (swap w) n) =
      z^(2*n) * (imbalance w)^2 := by
  rw [strip_swap, join_gap, strip_imbalance]
  ring

/-- At each side gate, the first bit is the outer endpoint (next to
the new gate), the second is the inner endpoint. Reserve each endpoint
when the corresponding connector is chosen. The old gate edge is
allowed only from 00. The connector weights are charged by forkRow. -/
def side (x z : R) (w : State R) (outer inner : Bool) : R :=
  match outer, inner with
  | false, false => (x^2 + z)*w.free + x*w.bottom + x*w.top + w.both
  | false, true  => x*w.free + w.bottom
  | true,  false => x*w.free + w.top
  | true,  true  => w.free

/-- A new cell has a deferred output edge, two alternating side gates
and three connectors. Only the middle connector is still undecided
once the output occupancy (b,t) is fixed. -/
def forkRow (x z : R) (l u : State R) (b t : Bool) : R :=
  (if b then z else 1) * (if t then z else 1) *
    (side x z l b false * side x z u t false +
     z * side x z l b true * side x z u t true)

def fork (x z : R) (l u : State R) : State R :=
  ⟨forkRow x z l u false false, forkRow x z l u true false,
   forkRow x z l u false true, forkRow x z l u true true⟩

def emptyGate : State R := ⟨1, 0, 0, 0⟩

/-- One central cell has a bent two-cell lower branch and a straight
two-cell upper branch. Each recursive step adds exactly one cell. -/
def wing (x z : R) : State R :=
  let leaf := step x z emptyGate
  let bent := fork x z emptyGate leaf
  let straight := step x z leaf
  fork x z bent straight

/-- Explicit wing data. For an occupancy with j matched gate endpoints,
a k-edge term has 20 + j - 2*k private unmatched vertices. The full
coefficient table is verified from the recursive rules in wing_eq. -/
def wingCoeffs (x z : R) : State R where
  free :=
    x^20 + 23*x^18*z + 221*x^16*z^2 + 1156*x^14*z^3 +
    3595*x^12*z^4 + 6812*x^10*z^5 + 7745*x^8*z^6 + 5007*x^6*z^7 +
    1657*x^4*z^8 + 228*x^2*z^9 + 9*z^10
  bottom :=
    x^19*z + 21*x^17*z^2 + 182*x^15*z^3 + 845*x^13*z^4 +
    2284*x^11*z^5 + 3658*x^9*z^6 + 3384*x^7*z^7 + 1685*x^5*z^8 +
    390*x^3*z^9 + 30*x*z^10
  top :=
    x^19*z + 21*x^17*z^2 + 182*x^15*z^3 + 845*x^13*z^4 +
    2283*x^11*z^5 + 3648*x^9*z^6 + 3349*x^7*z^7 + 1634*x^5*z^8 +
    362*x^3*z^9 + 25*x*z^10
  both :=
    x^18*z^2 + 19*x^16*z^3 + 147*x^14*z^4 + 599*x^12*z^5 +
    1390*x^10*z^6 + 1853*x^8*z^7 + 1361*x^6*z^8 + 497*x^4*z^9 +
    72*x^2*z^10 + 2*z^11

set_option maxHeartbeats 2000000 in
theorem wing_eq (x z : R) : wing x z = wingCoeffs x z := by
  simp only [wing, fork, forkRow, side, emptyGate, step, row,
    path, wingCoeffs, State.mk.injEq, if_true, Bool.false_eq_true, if_false]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem wing_imbalance (x z : R) :
    imbalance (wing x z) =
      x*z^5 * (x^10 + 10*x^8*z + 35*x^6*z^2 + 51*x^4*z^3 + 28*x^2*z^4 + 5*z^5) := by
  rw [wing_eq]
  simp only [imbalance, wingCoeffs]
  ring

/-- Left wing fixed by the half-turn, right wing in its original orientation. -/
def G (x z : R) (n : ℕ) : R :=
  join x z (swap (wing x z)) (strip x z (wing x z) n)

/-- Left wing fixed by the half-turn, right wing reflected. -/
def H (x z : R) (n : ℕ) : R :=
  join x z (swap (wing x z)) (strip x z (swap (wing x z)) n)

theorem weighted_gap (x z : R) (n : ℕ) :
    G x z n - H x z n =
      z^(2*n) *
        (x*z^5 * (x^10 + 10*x^8*z + 35*x^6*z^2 + 51*x^4*z^3 + 28*x^2*z^4 + 5*z^5))^2 := by
  rw [G, H, transfer_gap, wing_imbalance]

/-- Ordinary edge-counting convention. -/
theorem matching_gap (z : R) (n : ℕ) :
    G 1 z n - H 1 z n =
      z^(2*n) * (z^5 * (1 + 10*z + 35*z^2 + 51*z^3 + 28*z^4 + 5*z^5))^2 := by
  rw [weighted_gap]
  simp

/-- Unsigned defect convention. The result is independent of the strip length. -/
theorem p05_gap (x : R) (n : ℕ) :
    G x 1 n - H x 1 n =
      x^2 * (x^10 + 10*x^8 + 35*x^6 + 51*x^4 + 28*x^2 + 5)^2 := by
  rw [weighted_gap]
  simp [mul_pow]

theorem count_gap (n : ℕ) :
    G (1 : ℤ) 1 n - H 1 1 n = 16900 := by
  rw [p05_gap]
  decide

theorem count_ne (n : ℕ) : G (1 : ℤ) 1 n ≠ H 1 1 n := by
  intro h
  have hn := count_gap n
  rw [h, sub_self] at hn
  exact (by decide : (0 : ℤ) ≠ 16900) hn

/-- Sanity check at eleven rings, computed by kernel reduction. -/
theorem eleven_ring_counts :
    G (1 : ℤ) 1 1 = 27461146549 ∧ H (1 : ℤ) 1 1 = 27461129649 := by
  rw [G, H, wing_eq]
  decide

end Benzenoid.Transfer

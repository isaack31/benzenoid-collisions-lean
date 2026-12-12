import MatchWingBase

/-!
The actual edges of a five-ring wing, evaluated by branching on each
bond. At each intermediate gate the private vertices are forgotten by
the proved continuation rule. No point of the proof enumerates a large
truth table for the whole graph.
-/

namespace Benzenoid.Matching
open Benzenoid.Transfer Benzenoid.Infinite

private abbrev F := Fin 22

/- The lower two-ring part is bent, the upper one is straight. -/
private def bottomLeaf : List (F × F) := [(10,15),(15,19),(18,19),(14,18),(9,14)]
private def bottomInside : List F := [15,19,18,14]
private def bend : List (F × F) := [(0,1),(0,4),(4,9),(9,10),(5,10)]
private def bendInside : List F := [0,4,9,10]
private def topLeaf : List (F × F) := [(7,8),(8,13),(13,17),(16,17),(12,16)]
private def topInside : List F := [8,13,17,16]
private def line : List (F × F) := [(2,3),(3,7),(7,12),(11,12),(6,11)]
private def lineInside : List F := [3,7,12,11]
private def center : List (F × F) := [(1,20),(1,5),(5,6),(2,6),(2,21)]
private def centerInside : List F := [1,5,6,2]

def wingEdges : List (Fin 22 × Fin 22) :=
  (bottomLeaf ++ bend) ++ ((topLeaf ++ line) ++ center)

def wingPrivate : List (Fin 22) :=
  (bottomInside ++ bendInside) ++ ((topInside ++ lineInside) ++ centerInside)

theorem wingEdges_perm : wingEdges.Perm ((List.finRange 25).map wingEdge) := by
  decide +kernel

theorem wingPrivate_perm : wingPrivate.Perm ((List.finRange 20).map ix) := by
  decide +kernel

variable {R : Type*} [CommRing R]

private theorem lower_leaf (x z : R) (k : Bool → Bool → R) :
    scan z bottomLeaf [] (finish x bottomInside 10 9 k) =
    dot (step x z emptyGate) k := by
  simp [bottomLeaf, bottomInside, scan, finish, free, dot, step, row, path, emptyGate]
  ring

private theorem upper_leaf (x z : R) (k : Bool → Bool → R) :
    scan z topLeaf [] (finish x topInside 7 12 k) =
    dot (step x z emptyGate) k := by
  simp [topLeaf, topInside, scan, finish, free, dot, step, row, path, emptyGate]
  ring

private theorem bend_formula (x z : R) (w : State R) (k : Bool → Bool → R) :
    dot w (fun i j => scan z bend (mask 10 9 i j ++ []) (finish x bendInside 1 5 k)) =
    dot (fork x z emptyGate w) k := by
  simp [dot, mask, bend, bendInside, scan, finish, free, fork, forkRow, side, emptyGate]
  ring

private theorem line_formula (x z : R) (w : State R) (k : Bool → Bool → R) :
    dot w (fun i j => scan z line (mask 7 12 i j ++ []) (finish x lineInside 2 6 k)) =
    dot (step x z w) k := by
  simp [dot, mask, line, lineInside, scan, finish, free, step, row, path]
  ring

private theorem lower_branch (x z : R) (k : Bool → Bool → R) :
    scan z (bottomLeaf ++ bend) [] (finish x (bottomInside ++ bendInside) 1 5 k) =
    dot (fork x z emptyGate (step x z emptyGate)) k := by
  rw [peel x z bottomLeaf bend bottomInside bendInside [] 10 9 1 5 _
    k (lower_leaf x z) (by decide) (by decide) (by decide)]
  exact bend_formula x z _ k

private theorem upper_branch (x z : R) (k : Bool → Bool → R) :
    scan z (topLeaf ++ line) [] (finish x (topInside ++ lineInside) 2 6 k) =
    dot (step x z (step x z emptyGate)) k := by
  rw [peel x z topLeaf line topInside lineInside [] 7 12 2 6 _
    k (upper_leaf x z) (by decide) (by decide) (by decide)]
  exact line_formula x z _ k

set_option maxHeartbeats 1500000 in
private theorem center_formula (x z : R) (l u : State R) (k : Bool → Bool → R) :
    dot l (fun i j => dot u (fun p q =>
      scan z center (mask 2 6 p q ++ (mask 1 5 i j ++ []))
        (finish x centerInside 20 21 k))) =
    dot (fork x z l u) k := by
  simp [dot, mask, center, centerInside, scan, finish, free, fork, forkRow, side]
  ring

/-- The state used by the strip transfer is the matching generating
function of precisely the wing bonds, in the order certified by
wingEdges_perm. The continuation is arbitrary on the four gate masks. -/
theorem scan_wing (x z : R) (k : Bool → Bool → R) :
    scan z wingEdges [] (finish x wingPrivate 20 21 k) =
      dot (wing x z) k := by
  have h (i j : Bool) :=
    peel x z (topLeaf ++ line) center (topInside ++ lineInside) centerInside
      (mask 1 5 i j ++ []) 2 6 20 21 _ k (upper_branch x z)
      (by cases i <;> cases j <;> decide) (by decide) (by decide)
  rw [wingEdges, wingPrivate,
    peel x z (bottomLeaf ++ bend) _ (bottomInside ++ bendInside) _ [] 1 5 20 21 _
      k (lower_branch x z) (by decide) (by decide) (by decide)]
  simp only [h]
  exact center_formula x z _ _ k

end Benzenoid.Matching

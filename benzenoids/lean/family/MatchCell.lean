import MatchWingBase

/-! Advancing one hexagon charges the old gate and both internal vertices.
The next gate edge and the weights of its endpoints remain deferred. -/
namespace Benzenoid.Matching

open Benzenoid.Transfer
variable {R α : Type*} [CommRing R] [DecidableEq α]

def cellEdges (a b c d p q : α) : List (α × α) :=
  [(a,b),(a,c),(c,p),(b,d),(d,q)]

private def twoPaths (x z : R) (k : Bool → Bool → R) (u v : Bool) : R :=
  path x z u false * path x z v false * k false false +
  path x z u true  * path x z v false * k true false +
  path x z u false * path x z v true  * k false true +
  path x z u true  * path x z v true  * k true true

private def throughCell (x z : R) (k : Bool → Bool → R) (u v : Bool) : R :=
  twoPaths x z k u v + if u || v then 0 else z * twoPaths x z k true true

private theorem through_dot (x z : R) (k : Bool → Bool → R) (w : State R) :
    dot w (throughCell x z k) = dot (step x z w) k := by
  simp [dot,throughCell,twoPaths,step,row]
  ring

private theorem scan_single_cell (x z : R) (a b c d p q : α) (u : List α)
    (hn : [a,b,c,d,p,q].Nodup) (hc : c ∉ u) (hd : d ∉ u)
    (hp : p ∉ u) (hq : q ∉ u) (k : Bool → Bool → R) :
    scan z (cellEdges a b c d p q) u (finish x [a,b,c,d] p q k) =
    throughCell x z k (decide (a ∈ u)) (decide (b ∈ u)) := by
  simp [List.nodup_cons,not_or] at hn
  rcases hn with ⟨⟨ab,ac,ad,ap,aq⟩,⟨bc,bd,bp,bq⟩,⟨cd,cp,cq⟩,⟨dp,dq⟩,pq⟩
  by_cases ha : a ∈ u <;> by_cases hb : b ∈ u <;>
    simp [cellEdges,scan,finish,free,throughCell,twoPaths,path,ha,hb,hc,hd,hp,hq,
      ab,ac,ad,ap,aq,bc,bd,bp,bq,cd,cp,cq,dp,dq,pq,
      Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm ap,Ne.symm aq,
      Ne.symm bc,Ne.symm bd,Ne.symm bp,Ne.symm bq,
      Ne.symm cd,Ne.symm cp,Ne.symm cq,Ne.symm dp,Ne.symm dq,Ne.symm pq] <;> ring

theorem scan_cell (x z : R) (es : List (α × α)) (ps : List α) (a b c d p q : α)
    (w : State R)
    (hw : ∀ k : Bool → Bool → R, scan z es [] (finish x ps a b k) = dot w k)
    (hn : [a,b,c,d,p,q].Nodup) (hf : ∀ i ∈ [c,d,p,q], i ∉ vertices es)
    (hp : ∀ i ∈ [a,b,c,d,p,q], i ∉ ps) (k : Bool → Bool → R) :
    scan z (es ++ cellEdges a b c d p q) [] (finish x (ps ++ [a,b,c,d]) p q k) =
    dot (step x z w) k := by
  rw [scan_append, ← through_dot, ← hw]
  apply scan_congr
  intro u hu
  have fresh (i : α) (hi : i ∈ [c,d,p,q]) : i ∉ u :=
    fun m => hf i hi (hu i m)
  change scan z (cellEdges a b c d p q) u (finish x (ps ++ [a,b,c,d]) p q k) =
    free x ps u * throughCell x z k (decide (a ∈ u)) (decide (b ∈ u))
  rw [← scan_single_cell x z a b c d p q u hn (fresh c (by simp))
    (fresh d (by simp)) (fresh p (by simp)) (fresh q (by simp))]
  apply scan_factor
  · exact fun _ _ => Iff.rfl
  · intro l hl
    have old : free x ps (l ++ u) = free x ps u := by
      apply free_congr
      intro i hi
      have out : i ∉ l := by
        intro il
        have hcell := hl i il
        simp [cellEdges,vertices] at hcell
        apply hp i _ hi
        rcases hcell with h|h|h|h|h|h|h|h <;> simp [h]
      simp [out]
    simp only [finish,free_append,old,mul_assoc]

end Benzenoid.Matching

import MatchStrip
import Family

/-!
Verified order of processing. The coverage and lengths below imply that
every vertex and every edge of the geometric graph is used exactly once.
-/
namespace Benzenoid.Matching

open Benzenoid.Infinite
variable {n : ℕ}

private def wingOrder : List (Fin 25) :=
  [17,22,24,21,16,0,1,8,15,10,12,14,20,23,19,4,7,13,18,11,3,2,9,5,6]
private theorem wing_order : wingOrder.map wingEdge = wingEdges := by decide +kernel
private theorem wing_full : ∀ i, i ∈ wingOrder := by decide +kernel
def wingI (n : ℕ) (s : Bool) : List (E n) :=
  wingOrder.map fun i => .inl (s,i)

theorem wing_map (n : ℕ) (f s : Bool) : (wingI n s).map (ends f) = we n f s := by
  rw [wingI,we,← wing_order,List.map_map,List.map_map]
  rfl

def blockI (n j : ℕ) (h : j < n) : List (E n) :=
  [.inr (.inl ⟨j,by omega⟩),
   .inr (.inr (⟨2*j,by omega⟩,false)),.inr (.inr (⟨2*j+1,by omega⟩,false)),
   .inr (.inr (⟨2*j,by omega⟩,true)), .inr (.inr (⟨2*j+1,by omega⟩,true))]

theorem block_map (f : Bool) (n j : ℕ) (h : j < n) :
    (blockI n j h).map (ends f) = chunk n j := by
  simp [blockI,ends,chunk,cellEdges,col,Fin.ext_iff]; omega

def prefixI (n : ℕ) : (k : ℕ) → k ≤ n → List (E n)
  | 0, _ => wingI n false
  | k+1, h => prefixI n k (by omega) ++ blockI n k h

theorem prefix_map (f : Bool) {k : ℕ} (h : k ≤ n) :
    (prefixI n k h).map (ends f) = prefixE n f k := by
  induction k with
  | zero => rw [prefixI,prefixE,wing_map]
  | succ k ih => rw [prefixI,prefixE,List.map_append,ih,block_map]

private theorem prefix_full {k : ℕ} (h : k ≤ n) (i : E n) :
    i ∈ wingI n false ∨ (∃ j, ∃ hj : j < k, i ∈ blockI n j (by omega)) →
    i ∈ prefixI n k h := by
  induction k with
  | zero =>
    rintro (inw|⟨j,hj,_⟩)
    · exact inw
    · omega
  | succ k ih =>
    rw [prefixI,List.mem_append]
    rintro (inw|⟨j,hj,inb⟩)
    · exact .inl (ih (by omega) (.inl inw))
    · by_cases eq : j = k
      · subst j; exact .inr inb
      · exact .inl (ih (by omega) (.inr ⟨j,by omega,inb⟩))

def lastI (n : ℕ) : E n := .inr (.inl ⟨n,by omega⟩)
def allI (n : ℕ) := prefixI n n le_rfl ++ (wingI n true ++ [lastI n])
def out (n : ℕ) (b : Bool) : V n := .inr (endK n true,b)
def allV (n : ℕ) (f : Bool) :=
  prefixP n f n ++ (wp n f true ++ [out n false,out n true])

theorem all_map (n : ℕ) (f : Bool) :
    (allI n).map (ends f) = prefixE n f n ++ (we n f true ++ [(out n false,out n true)]) := by
  rw [allI,List.map_append,List.map_append,prefix_map,wing_map]
  rfl

theorem allI_full (i : E n) : i ∈ allI n := by
  rw [allI,List.mem_append,List.mem_append]
  rcases i with ⟨s,a⟩|k|⟨k,b⟩
  · have hin : (Sum.inl (s,a) : E n) ∈ wingI n s :=
      List.mem_map.mpr ⟨a,wing_full a,rfl⟩
    cases s
    · exact .inl (prefix_full _ _ (.inl hin))
    · exact .inr (.inl hin)
  · by_cases lt : k.val < n
    · exact .inl (prefix_full _ _ (.inr ⟨k.val,lt,by simp [blockI]⟩))
    · right; right
      simp [lastI,Fin.ext_iff]; omega
  · have h : k.val / 2 < n := by omega
    refine .inl (prefix_full _ _ (.inr ⟨k.val/2,h,?_⟩))
    cases b <;> simp [blockI,Fin.ext_iff] <;> omega

theorem allV_full (f : Bool) (v : V n) : v ∈ allV n f := by
  rw [allV,List.mem_append,List.mem_append,mem_prefixP le_rfl,mem_wp]
  rcases v with ⟨s,i⟩|⟨k,b⟩
  · cases s <;> simp
  · cases b <;> simp [out,endK,Fin.ext_iff] <;> omega

private theorem prefixI_length {k : ℕ} (h : k ≤ n) : (prefixI n k h).length = 25 + 5*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixI,List.length_append,ih]
    simp [blockI]; omega

private theorem prefixP_length (n : ℕ) (f : Bool) (k : ℕ) :
    (prefixP n f k).length = 20 + 4*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prefixP,ih]; omega

private theorem full_once {A : Type} [DecidableEq A] [Fintype A] (l : List A)
    (full : ∀ a, a ∈ l) (len : l.length = Fintype.card A) : l.Nodup := by
  have eq : l.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall (fun a => List.mem_toFinset.mpr (full a))
  have card : l.toFinset.card = l.length := by rw [eq,Finset.card_univ,len]
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset A))).mp card

theorem allI_once (n : ℕ) : (allI n).Nodup := by
  apply full_once _ allI_full
  rw [allI,List.length_append,List.length_append,prefixI_length,size_graph]
  change 25 + 5*n + (25+1) = _
  omega

theorem allV_once (n : ℕ) (f : Bool) : (allV n f).Nodup := by
  apply full_once _ (allV_full f)
  rw [allV,List.length_append,List.length_append,prefixP_length,order_graph]
  change 20 + 4*n + (20+2) = _
  omega

end Benzenoid.Matching

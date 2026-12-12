import StripMetric

namespace Benzenoid.Infinite
variable {n : ℕ}

theorem vertical (f : Bool) (k : Fin (2*n+1)) (h : k.val % 2 = 0) (b : Bool) :
    Adj f (.inr (k,!b) : V n) (.inr (k,b)) := by
  refine ⟨.inr (.inl ⟨k.val/2, by omega⟩), ?_⟩
  have hh : (⟨2*(k.val/2), by omega⟩ : Fin (2*n+1)) = k := Fin.ext (by simp; omega)
  cases b <;> simp [ends,hh]

theorem horizontal (f : Bool) (k l : Fin (2*n+1))
    (h : k.val+1 = l.val ∨ l.val+1 = k.val) (b : Bool) :
    Adj f (.inr (k,b) : V n) (.inr (l,b)) := by
  rcases h with h|h
  · exact ⟨.inr (.inr (⟨k.val, by omega⟩,b)), .inl (by simp [ends,h])⟩
  · exact ⟨.inr (.inr (⟨l.val, by omega⟩,b)), .inr (by simp [ends,h])⟩

theorem emb_adj (n : ℕ) (f s : Bool) (i j : Fin 22) (h : localAdj i j) :
    Adj f (emb n f s i) (emb n f s j) := by
  obtain ⟨e,he⟩ := h
  by_cases lt : e.val < 25
  · rw [localEnds,dif_pos lt] at he
    refine ⟨.inl (s,⟨e.val,lt⟩), ?_⟩
    rcases he with he|he <;> simp [ends,he]
  · rw [localEnds,dif_neg lt] at he
    have hg : Adj f (emb n f s 20) (emb n f s 21) := by
      change Adj f (emb n f s (gi false)) (emb n f s (gi true))
      rw [emb_gi,emb_gi]
      have hflip : lane f s false = !(lane f s true) := by cases f <;> cases s <;> rfl
      unfold gate; rw [hflip]; apply vertical
      cases s <;> simp [endK]
    rcases he with he|he <;> cases he
    · exact hg
    · obtain ⟨e,he⟩ := hg
      exact ⟨e,he.symm⟩

theorem emb_prec (n : ℕ) (f s : Bool) (i j : Fin 22) (h : i ≠ j) :
    ∃ z, Adj f z (emb n f s j) ∧ dist f (emb n f s i) (emb n f s j)
        = dist f (emb n f s i) z + 1 := by
  obtain ⟨k,hk,hk'⟩ := wd_prec i j h
  exact ⟨emb n f s k,emb_adj n f s _ _ hk,by rw [dist_local,dist_local,hk']⟩

theorem rail_source (f : Bool) (u : V n) : ∃ k : Fin (2*n+1), ∃ b d,
    (∀ (l : Fin (2*n+1)) c, dist f u (.inr (l,c)) = d + railD k.val l.val b c) ∧
    (u ≠ .inr (k,b) → ∃ z, Adj f z (.inr (k,b)) ∧ dist f u (.inr (k,b)) = dist f u z + 1) := by
  rcases u with ⟨s,i⟩|⟨k,b⟩
  · refine ⟨endK n s,pref f s i,rad i,fun l c => ?_,fun _ => ?_⟩
    · rw [dist,rail_end,Nat.add_assoc]
    · have h : ix i ≠ gi (near i) := by
        intro e; have := congrArg Fin.val e
        unfold ix gi at this; split at this <;> simp at this <;> omega
      have hh := emb_prec n f s _ _ h
      rw [emb_gi,emb_ix] at hh
      exact hh
  · exact ⟨k,b,0,fun l c => by simp [dist],fun h => False.elim (h rfl)⟩

theorem rail_prec (f : Bool) (k l : Fin (2*n+1)) (b c : Bool)
    (hne : k ≠ l ∨ b ≠ c) :
    ∃ (j : Fin (2*n+1)) (a : Bool), Adj f (.inr (j,a) : V n) (.inr (l,c)) ∧
      railD k.val l.val b c = railD k.val j.val b a + 1 := by
  by_cases h : b ≠ c ∧ l.val % 2 = 0
  · refine ⟨l,!c,vertical f l h.2 c,?_⟩
    have e : b = !c := by cases b <;> cases c <;> simp_all
    rw [e]; unfold railD span; split_ifs <;> simp_all; omega
  have odd (e : b ≠ c) : l.val % 2 = 1 := by
    have he : l.val % 2 ≠ 0 := fun p => h ⟨e,p⟩
    omega
  by_cases e : k.val = l.val
  · have ne := hne.resolve_left (not_not.mpr (Fin.ext e))
    have := odd ne
    refine ⟨⟨l.val-1, by omega⟩, c, horizontal f _ _ (.inl (by simp; omega)) c, ?_⟩
    simp only [railD,span,if_neg ne]; split_ifs <;> omega
  by_cases lt : k.val < l.val
  · refine ⟨⟨l.val-1, by omega⟩, c, horizontal f _ _ (.inl (by simp; omega)) c, ?_⟩
    by_cases he : b = c
    · simp [railD,span,he]; omega
    · have := odd he; simp only [railD,span,if_neg he]; split_ifs <;> omega
  · refine ⟨⟨l.val+1, by omega⟩, c, horizontal f _ _ (.inr rfl) c, ?_⟩
    by_cases he : b = c
    · simp [railD,span,he]; omega
    · have := odd he; simp only [railD,span,if_neg he]; split_ifs <;> omega

theorem dist_prec (f : Bool) (u v : V n) (h : u ≠ v) :
    ∃ z, Adj f z v ∧ dist f u v = dist f u z + 1 := by
  rcases v with ⟨s,j⟩|⟨l,c⟩
  · obtain ⟨i,d,eq,hi⟩ := wing_source f s u
    obtain ⟨k,hk,hk'⟩ := wd_prec i (ix j) (fun he => h (hi j he))
    rw [← emb_ix n f s j]
    exact ⟨_,emb_adj n f s _ _ hk,by rw [eq,eq,hk',Nat.add_assoc]⟩
  · obtain ⟨k,b,d,eq,base⟩ := rail_source f u
    by_cases same : k = l ∧ b = c
    · obtain ⟨rfl,rfl⟩ := same
      exact base h
    · obtain ⟨j,a,hj,hj'⟩ := rail_prec f k l b c (not_and_or.mp same)
      exact ⟨_,hj,by rw [eq,eq,hj',Nat.add_assoc]⟩

theorem dist_lip (f : Bool) (u : V n) (e : E n) :
    close (dist f u (ends f e).1) (dist f u (ends f e).2) := by
  rcases e with ⟨s,j⟩|e
  · obtain ⟨i,d,eq,_⟩ := wing_source f s u
    simp only [ends,eq]
    have h := wd_lip i ⟨j.val, by omega⟩
    rw [localEnds, dif_pos (show j.val < 25 from j.isLt)] at h
    exact ⟨by rw [Nat.add_assoc]; exact Nat.add_le_add_left h.1 _,
           by rw [Nat.add_assoc]; exact Nat.add_le_add_left h.2 _⟩
  · obtain ⟨k,b,d,eq,_⟩ := rail_source f u
    rcases e with m|⟨l,c⟩
    · simp only [ends,eq,close,railD,span]; split_ifs <;> omega
    · simp only [ends,eq,close,railD,span]; split_ifs <;> omega

inductive Walk (f : Bool) (x : V n) : V n → ℕ → Prop
  | start : Walk f x x 0
  | step {y z : V n} {l : ℕ} : Walk f x y l → Adj f y z → Walk f x z (l+1)

theorem walk_lower {f : Bool} {x y : V n} {l : ℕ} (h : Walk f x y l) : dist f x y ≤ l := by
  induction h with
  | start => exact le_of_eq (dist_self _ _)
  | @step y z l _ adj ih =>
    obtain ⟨e,he⟩ := adj
    have a := dist_lip f x e
    rcases he with he|he <;> rw [he] at a <;> simp only [close] at a <;> omega

theorem walk_exact (f : Bool) (x y : V n) : Walk f x y (dist f x y) := by
  by_cases h : x = y
  · subst y; rw [dist_self]; exact .start
  · obtain ⟨z,adj,e⟩ := dist_prec f x y h
    rw [e]
    exact .step (walk_exact f x z) adj
termination_by dist f x y
decreasing_by omega

theorem shortest (f : Bool) (x y : V n) :
    Walk f x y (dist f x y) ∧ ∀ l, Walk f x y l → dist f x y ≤ l :=
  ⟨walk_exact f x y, fun _ => walk_lower⟩

theorem map_walk {f g : Bool} (p : V n → V n)
    (h : ∀ x y, Adj f x y → Adj g (p x) (p y))
    {x y : V n} {l : ℕ} (w : Walk f x y l) : Walk g (p x) (p y) l := by
  induction w with
  | start => exact .start
  | step _ a ih => exact .step ih (h _ _ a)

theorem iso_dist {f g : Bool} (p : V n ≃ V n)
    (h : ∀ x y, Adj f x y ↔ Adj g (p x) (p y)) (x y : V n) :
    dist f x y = dist g (p x) (p y) := by
  have inv : ∀ a b, Adj g a b → Adj f (p.symm a) (p.symm b) := by
    intro a b; rw [h]; simp
  have low := walk_lower (map_walk p.symm inv (walk_exact g (p x) (p y)))
  simp only [Equiv.symm_apply_apply] at low
  exact le_antisymm low (walk_lower (map_walk p (fun a b => (h a b).mp) (walk_exact f x y)))

end Benzenoid.Infinite

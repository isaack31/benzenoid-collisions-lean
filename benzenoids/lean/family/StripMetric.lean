import Wing

namespace Benzenoid.Infinite
variable {n : ℕ}

theorem pen_symm (a b : Bool) : pen a b = pen b a := by simp [pen, eq_comm]
theorem pen_lane : ∀ f s a b, pen (lane f s a) (lane f s b) = pen a b := by decide
theorem lane_inv : ∀ f s b, lane f s (lane f s b) = b := by decide
theorem pen_one_lane : ∀ f s a b, pen a (lane f s b) = pen (lane f s a) b := by decide

theorem emb_ix (n : ℕ) (f s : Bool) (i : Fin 20) :
    emb n f s (ix i) = .inl (s,i) := by simp [emb,ix]
theorem emb_gi (n : ℕ) (f s b : Bool) :
    emb n f s (gi b) = gate n f s b := by cases b <;> rfl
theorem parts (i : Fin 22) : (∃ j, i = ix j) ∨ ∃ b, i = gi b := by
  by_cases h : i.val < 20
  · exact .inl ⟨⟨i.val,h⟩, rfl⟩
  · right
    by_cases h' : i.val = 20
    · exact ⟨false, Fin.ext h'⟩
    · exact ⟨true, Fin.ext (by change i.val = 21; omega)⟩

theorem rail_symm (k l : ℕ) (a b : Bool) : railD k l a b = railD l k b a := by
  unfold railD span
  split_ifs <;> simp_all <;> omega
theorem dist_symm (f : Bool) (x y : V n) : dist f x y = dist f y x := by
  rcases x with ⟨s,i⟩|⟨k,b⟩ <;> rcases y with ⟨t,j⟩|⟨l,c⟩
  · simp only [dist]
    by_cases e : s = t
    · subst t; simp [wd_symm]
    · rw [if_neg e, if_neg (Ne.symm e), pen_symm]; omega
  · rfl
  · rfl
  · exact rail_symm _ _ _ _
theorem dist_self (f : Bool) (x : V n) : dist f x x = 0 := by
  rcases x with ⟨s,i⟩|⟨k,b⟩ <;> simp [dist,wd_self,railD,span]

theorem rail_end (n : ℕ) (s : Bool) (k : Fin (2*n+1)) (a b : Bool) :
    railD (endK n s).val k.val a b = gap n s k.val + pen a b := by
  cases s <;> simp [endK,railD,gap,pen,span]; omega

theorem dist_local (n : ℕ) (f s : Bool) (i j : Fin 22) :
    dist f (emb n f s i) (emb n f s j) = wd i j := by
  rcases parts i with ⟨i,rfl⟩|⟨a,rfl⟩ <;> rcases parts j with ⟨j,rfl⟩|⟨b,rfl⟩
  · simp [emb_ix,dist]
  · rw [emb_ix,emb_gi,wd_gate]; simp only [gate,dist,pref,pen_lane]
    cases s <;> simp [gap,endK]
  · rw [dist_symm,wd_symm,emb_ix,emb_gi,wd_gate]; simp only [gate,dist,pref,pen_lane]
    cases s <;> simp [gap,endK]
  · rw [emb_gi,emb_gi,wd_gg]; simp only [gate,dist,rail_end,pen_lane]
    cases s <;> simp [gap,endK]

/-- Every source looks, within one wing, like a local source plus an offset. -/
theorem wing_source (f s : Bool) (u : V n) :
    ∃ (i : Fin 22) (d : ℕ), (∀ j, dist f u (emb n f s j) = d + wd i j) ∧
      (∀ j : Fin 20, i = ix j → u = .inl (s,j)) := by
  rcases u with ⟨t,k⟩|⟨l,b⟩
  · by_cases eq : t = s
    · subst t
      refine ⟨ix k,0,fun j => ?_,fun j h => ?_⟩
      · rw [Nat.zero_add, ← dist_local n f s (ix k), emb_ix]
      · have : k = j := Fin.ext (congrArg (Fin.val (n:=22)) h)
        rw [this]
    · refine ⟨gi (lane f s (pref f t k)),rad k + 2*n,fun j => ?_,?_⟩
      · rcases parts j with ⟨j,rfl⟩|⟨b,rfl⟩
        · rw [emb_ix,dist,if_neg eq,wd_symm,wd_gate,pen_symm,pen_one_lane]
          unfold pref; omega
        · rw [emb_gi,wd_gg]; simp only [gate,dist,pen_one_lane]
          cases t <;> cases s <;> simp_all [gap,endK]
      · intro j h
        have := congrArg Fin.val h
        unfold gi ix at this; split at this <;> simp at this <;> omega
  · refine ⟨gi (lane f s b),gap n s l.val,fun j => ?_,?_⟩
    · rcases parts j with ⟨j,rfl⟩|⟨a,rfl⟩
      · rw [emb_ix,dist,wd_symm,wd_gate,pen_one_lane]
        unfold pref; omega
      · rw [emb_gi,wd_gg]; simp only [gate,dist,rail_symm l.val,rail_end]
        rw [pen_symm,pen_one_lane]
    · intro j h
      have := congrArg Fin.val h
      unfold gi ix at this; split at this <;> simp at this <;> omega

end Benzenoid.Infinite

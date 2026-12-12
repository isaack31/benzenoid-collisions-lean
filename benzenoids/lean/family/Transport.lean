import Paths

/-!
For t = false retain the strip and the left wing. For t = true reflect
the strip and retain the right wing in its own local coordinates.
In either case pair the other wing (side t) profile by profile, not
necessarily by an isometry. The pairing of its edges is independent
of the pairing of its vertices.
-/
namespace Benzenoid.Infinite
variable {n : ℕ}

def reV (i : Fin 20) : Fin 20 :=
  ([3,2,1,0,7,6,5,4,9,8,11,10,15,14,13,12,19,18,17,16] : List (Fin 20))[i.val]'i.isLt

def reE (e : Fin 25) : Fin 25 :=
  ([4,7,5,6,0,2,3,1,12,9,11,10,8,15,16,13,14,18,17,22,21,20,19,24,23] :
    List (Fin 25))[e.val]'e.isLt

def reW (i : Fin 22) : Fin 22 :=
  if h : i.val < 20 then ix (reV ⟨i.val,h⟩) else gi (decide (i.val = 20))

theorem reV_inv : ∀ i, reV (reV i) = i := by decide +kernel
theorem reE_inv : ∀ e, reE (reE e) = e := by decide +kernel
theorem re_rad : ∀ i, rad (reV i) = rad i := by decide +kernel
theorem re_near : ∀ i, near (reV i) = !(near i) := by decide +kernel
theorem re_ix (i) : reW (ix i) = ix (reV i) := by simp [reW,ix]
theorem re_gi : ∀ b, reW (gi b) = gi (!b) := by decide +kernel

theorem re_edge : ∀ (b : Bool) (e : Fin 25),
    min (wd (gi b) (reW (wingEdge e).1)) (wd (gi b) (reW (wingEdge e).2)) =
    min (wd (gi b) (wingEdge (reE e)).1) (wd (gi b) (wingEdge (reE e)).2) := by
  decide +kernel

def mv (t : Bool) : V n → V n
  | .inl (s,i) => .inl (s, if s = t then reV i else i)
  | .inr (k,b) => .inr (k,b ^^ t)

def me (t : Bool) : E n → E n
  | .inl (s,e) => .inl (s, if s = t then reE e else e)
  | .inr (.inl k) => .inr (.inl k)
  | .inr (.inr (k,b)) => .inr (.inr (k,b ^^ t))

def Inside (t : Bool) : V n → Prop
  | .inl (s,_) => s = t
  | .inr _ => False

def InsideE (t : Bool) : E n → Prop
  | .inl (s,_) => s = t
  | .inr _ => False

theorem mv_inv (t : Bool) (x : V n) : mv t (mv t x) = x := by
  rcases x with ⟨s,i⟩|⟨k,b⟩
  · simp only [mv]; split_ifs <;> simp [reV_inv]
  · simp [mv]
theorem me_inv (t : Bool) (e : E n) : me t (me t e) = e := by
  rcases e with ⟨s,i⟩|k|⟨k,b⟩
  · simp only [me]; split_ifs <;> simp [reE_inv]
  · rfl
  · simp [me]

theorem mv_inside (t : Bool) (x : V n) : Inside t (mv t x) ↔ Inside t x := by
  rcases x with ⟨s,i⟩|⟨k,b⟩ <;> rfl
theorem me_inside (t : Bool) (e : E n) : InsideE t (me t e) ↔ InsideE t e := by
  rcases e with ⟨s,i⟩|k|⟨k,b⟩ <;> rfl

theorem mv_emb (n : ℕ) (t s : Bool) (i : Fin 22) :
    mv t (emb n false s i) = emb n true s (if s = t then reW i else i) := by
  rcases parts i with ⟨j,rfl⟩|⟨b,rfl⟩
  · rw [emb_ix,mv]; split_ifs <;> simp [re_ix,emb_ix]
  · cases t <;> cases s <;> cases b <;> rfl

theorem move_lane : ∀ t s b, lane true s (if s = t then !b else b) = (lane false s b ^^ t) := by
  decide
theorem move_pref (t s : Bool) (i : Fin 20) :
    pref true s (if s = t then reV i else i) = (pref false s i ^^ t) := by
  unfold pref
  rw [← move_lane]
  split_ifs <;> simp [re_near]
theorem move_rad (t s : Bool) (i : Fin 20) :
    rad (if s = t then reV i else i) = rad i := by split <;> simp [re_rad]
theorem xor_pen : ∀ a b t, pen (a ^^ t) (b ^^ t) = pen a b := by decide

/-- Distances are preserved except possibly inside the rearranged wing. -/
theorem move_dist (t : Bool) (x y : V n) (h : ¬ Inside t x ∨ ¬ Inside t y) :
    dist false x y = dist true (mv t x) (mv t y) := by
  rcases x with ⟨s,i⟩|⟨k,b⟩ <;> rcases y with ⟨r,j⟩|⟨l,c⟩
  · by_cases eq : s = r
    · subst r
      simp only [Inside,or_self] at h
      simp [mv,h,dist]
    · simp only [mv,dist,if_neg eq,move_pref,move_rad,xor_pen]
  · simp only [mv,dist,move_rad,move_pref,xor_pen]
  · simp only [mv,dist,move_rad,move_pref,xor_pen]
  · cases b <;> cases c <;> cases t <;> simp [mv,dist,railD]

def edgeD (f : Bool) (x : V n) (e : E n) : ℕ :=
  min (dist f x (ends f e).1) (dist f x (ends f e).2)

theorem emb_out (n : ℕ) (f s t : Bool) (i : Fin 22) (h : s ≠ t) :
    ¬ Inside t (emb n f s i) := by
  rcases parts i with ⟨j,rfl⟩|⟨b,rfl⟩ <;> simp [emb_ix,emb_gi,Inside,gate,h]

theorem move_edge_off (t : Bool) (x : V n) (e : E n) (h : ¬ InsideE t e) :
    edgeD false x e = edgeD true (mv t x) (me t e) := by
  rcases e with ⟨s,i⟩|k|⟨k,b⟩
  · change s ≠ t at h
    simp only [edgeD,me,ends,if_neg h]
    rw [move_dist t x _ (.inr (emb_out _ _ _ _ _ h)),move_dist t x _ (.inr (emb_out _ _ _ _ _ h)),
        mv_emb,mv_emb,if_neg h,if_neg h]
  · simp only [edgeD,me,ends]
    rw [move_dist t x _ (.inr (by simp [Inside])),move_dist t x _ (.inr (by simp [Inside]))]
    cases t
    · rfl
    · exact min_comm _ _
  · simp only [edgeD,me,ends]
    rw [move_dist t x _ (.inr (by simp [Inside])),move_dist t x _ (.inr (by simp [Inside]))]
    rfl

theorem move_edge (t : Bool) (x : V n) (e : E n) (h : ¬ Inside t x ∨ ¬ InsideE t e) :
    edgeD false x e = edgeD true (mv t x) (me t e) := by
  by_cases he : InsideE t e
  · have hx := h.resolve_right (not_not.mpr he)
    rcases e with ⟨s,i⟩|e
    · change s = t at he
      subst s
      obtain ⟨j,d,eq,hj⟩ := wing_source true t (mv t x)
      rcases parts j with ⟨j,rfl⟩|⟨b,rfl⟩
      · have heq := hj j rfl
        exact False.elim (hx ((mv_inside t x).mp (by rw [heq]; rfl)))
      · simp only [edgeD,ends,me,if_true]
        rw [move_dist t x _ (.inl hx),move_dist t x _ (.inl hx)]
        simp only [mv_emb,if_true,eq,Nat.add_min_add_left,re_edge]
    · exact False.elim he
  · exact move_edge_off t x e he

end Benzenoid.Infinite

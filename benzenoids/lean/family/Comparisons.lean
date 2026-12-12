import Transport

/-!
For a pair spanning the two wings, transport by profile in the wing
of smaller radius. On that wing both before and after the transport,
all comparisons strictly favour the vertex in it. Elsewhere distances
of both sources are preserved. In a tie either side can be used.
-/
namespace Benzenoid.Infinite
variable {n : ℕ}

theorem wing_bound : ∀ i j, wd (ix i) (ix j) ≤ rad i + rad j + 1 := by decide +kernel

/-- x is on side t, y is opposite and at least as far from its gate. -/
def Across (t : Bool) (x y : V n) : Prop :=
  ∃ i j, x = .inl (t,i) ∧ y = .inl (!t,j) ∧ rad i ≤ rad j

theorem across_move {t : Bool} {x y : V n} (h : Across t x y) :
    Across t (mv t x) (mv t y) := by
  obtain ⟨i,j,rfl,rfl,hij⟩ := h
  exact ⟨reV i,j,by simp [mv],by simp [mv],by rwa [re_rad]⟩

theorem dominates (hn : 0 < n) (f : Bool) {t : Bool} {x y : V n} (h : Across t x y)
    (k : Fin 22) : dist f x (emb n f t k) < dist f y (emb n f t k) := by
  obtain ⟨i,j,rfl,rfl,hij⟩ := h
  have p : ∀ a b, pen a b ≤ 1 := by intro a b; unfold pen; split <;> omega
  rcases parts k with ⟨k,rfl⟩|⟨b,rfl⟩
  · rw [emb_ix]; simp only [dist, if_true,Bool.not_eq_self,if_false]
    have := wing_bound i k
    omega
  · rw [emb_gi]
    have := p (pref f t i) (lane f t b)
    cases t <;> simp [dist,gate,gap,endK] at * <;> omega

theorem ahead (hn : 0 < n) (f : Bool) {t : Bool} {x y : V n} (h : Across t x y)
    {w : V n} (hw : Inside t w) : dist f x w < dist f y w := by
  rcases w with ⟨s,i⟩|w
  · change s = t at hw
    subst s
    simpa only [emb_ix] using dominates hn f h (ix i)
  · exact False.elim hw

theorem aheadE (hn : 0 < n) (f : Bool) {t : Bool} {x y : V n} (h : Across t x y)
    {e : E n} (he : InsideE t e) : edgeD f x e < edgeD f y e := by
  rcases e with ⟨s,i⟩|e
  · change s = t at he
    subst s
    have a := dominates hn f h (wingEdge i).1
    have b := dominates hn f h (wingEdge i).2
    simp only [edgeD, ends]
    omega
  · exact False.elim he

def Good (t : Bool) (x y : V n) : Prop :=
  (Inside t x → Across t x y) ∧ (Inside t y → Across t y x)
theorem Good.symm {t : Bool} {x y : V n} (h : Good t x y) : Good t y x := ⟨h.2,h.1⟩

/-- For targets in the strip or on the retained side, both distances
are unchanged. For targets in the other wing, use strict dominance. -/
theorem move_lt (hn : 0 < n) {t : Bool} {x y : V n} (h : Good t x y) (w : V n) :
    dist false x w < dist false y w ↔
      dist true (mv t x) (mv t w) < dist true (mv t y) (mv t w) := by
  by_cases hw : Inside t w
  · have hm := (mv_inside t w).mpr hw
    by_cases hx : Inside t x
    · exact iff_of_true (ahead hn false (h.1 hx) hw) (ahead hn true (across_move (h.1 hx)) hm)
    by_cases hy : Inside t y
    · exact iff_of_false (not_lt.mpr (ahead hn false (h.2 hy) hw).le)
        (not_lt.mpr (ahead hn true (across_move (h.2 hy)) hm).le)
    rw [move_dist t x w (.inl hx), move_dist t y w (.inl hy)]
  · rw [move_dist t x w (.inr hw), move_dist t y w (.inr hw)]

theorem move_ne (hn : 0 < n) {t : Bool} {x y : V n} (h : Good t x y) (e : E n) :
    edgeD false x e ≠ edgeD false y e ↔
      edgeD true (mv t x) (me t e) ≠ edgeD true (mv t y) (me t e) := by
  by_cases he : InsideE t e
  · have hm := (me_inside t e).mpr he
    by_cases hx : Inside t x
    · exact iff_of_true (aheadE hn false (h.1 hx) he).ne
        (aheadE hn true (across_move (h.1 hx)) hm).ne
    by_cases hy : Inside t y
    · exact iff_of_true (aheadE hn false (h.2 hy) he).ne'
        (aheadE hn true (across_move (h.2 hy)) hm).ne'
    rw [move_edge t x e (.inl hx), move_edge t y e (.inl hy)]
  · rw [move_edge t x e (.inr he), move_edge t y e (.inr he)]

/-- The selected side is unchanged by the transport. This makes
the transport a bijection of pairs even though it depends on the pair. -/
def chooseSide : V n → V n → Bool
  | .inl (s,i), .inl (t,j) => if s = t then !s else if rad i ≤ rad j then s else t
  | .inl (s,_), .inr _ => !s
  | .inr _, .inl (s,_) => !s
  | .inr _, .inr _ => false

theorem choice_good (x y : V n) : Good (chooseSide x y) x y := by
  rcases x with ⟨s,i⟩|⟨k,b⟩ <;> rcases y with ⟨t,j⟩|⟨l,c⟩
  · cases s <;> cases t <;> by_cases h : rad i ≤ rad j <;>
      simp [Good,chooseSide,Inside,Across,h] <;> omega
  all_goals simp [Good,chooseSide,Inside]

theorem choice_move (t : Bool) (x y : V n) : chooseSide (mv t x) (mv t y) = chooseSide x y := by
  rcases x with ⟨s,i⟩|⟨k,b⟩ <;> rcases y with ⟨r,j⟩|⟨l,c⟩
  · simp only [mv,chooseSide,move_rad]
  all_goals rfl

def mpair (p : V n × V n) : V n × V n :=
  let t := chooseSide p.1 p.2
  (mv t p.1, mv t p.2)
theorem mpair_inv (p : V n × V n) : mpair (mpair p) = p := by
  simp only [mpair,choice_move,mv_inv]

end Benzenoid.Infinite

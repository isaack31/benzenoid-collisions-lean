import Benzenoid

/-! Eliminate the certificate tables from the public theorem statements. -/
namespace Benzenoid

/-- Ordinary shortest-walk length, with an arbitrary zero convention on
unreachable pairs. Our conclusion also asserts reachability for every pair. -/
noncomputable def distance (g : Graph) (u v : Nat) : Nat := by
  classical
  exact if h : ∃ k, Shortest g u v k then Classical.choose h else 0

theorem distance_value {g : Graph} {d : Table} (hd : IsMetric g d)
    {u v : Nat} (hu : u ∈ g.vertices) (hv : v ∈ g.vertices) :
    distance g u v = d u v := by
  have p := hd u hu v hv
  have ex : ∃ k, Shortest g u v k := ⟨_, p⟩
  have q := Classical.choose_spec ex
  rw [distance, dif_pos ex]
  exact Nat.le_antisymm (q.2 _ p.1) (p.2 _ q.1)

theorem rows_congr {g : Graph} {f f' : Nat → Nat → Nat}
    (eq : ∀ u ∈ g.vertices, ∀ v ∈ g.vertices, f u v = f' u v) :
    pairRows f g.vertices = pairRows f' g.vertices := by
  rw [pairRows, pairRows, List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro u hu
  apply List.map_congr_left
  intro v hv
  exact eq u hu v (List.mem_range.mpr (Nat.lt_trans
    (List.mem_range.mp hv) (List.mem_range.mp hu)))

theorem terms_at_distance {g : Graph} {d : Table} (wf : g.WellFormed)
    (hd : IsMetric g d) :
    p04 g (distance g) = p04 g d ∧ p06 g (distance g) = p06 g d ∧
    p13 g (distance g) = p13 g d := by
  refine ⟨?_, ?_, ?_⟩
  · apply List.map_congr_left
    intro u hu
    exact congrArg List.sum <| List.map_congr_left fun _ hv => distance_value hd hu hv
  · apply rows_congr
    intro u hu v hv
    apply List.countP_congr
    intro e he
    obtain ⟨h₁, h₂⟩ := wf.2 e he
    have a : e.1 ∈ g.vertices := List.mem_range.mpr (Nat.lt_trans h₁ h₂)
    have b : e.2 ∈ g.vertices := List.mem_range.mpr h₂
    simp only [edgeDist, distance_value hd hu a, distance_value hd hu b,
      distance_value hd hv a, distance_value hd hv b]
  · have closer_eq : ∀ u ∈ g.vertices, ∀ v ∈ g.vertices,
        closer g (distance g) u v = closer g d u v := by
      intro u hu v hv
      apply List.countP_congr
      intro w hw
      simp only [distance_value hd hu hw, distance_value hd hv hw]
    apply rows_congr
    intro u hu v hv
    rw [score13, score13, closer_eq u hu v hv, closer_eq v hv u hu]

/-- Statement without auxiliary encodings. `Shape` includes the cell count,
edge connectivity and the Euler count. `SameThree` compares *all* coefficients. -/
def Witness (n : Nat) (s t : List Cell) : Prop :=
  Shape n s ∧ Shape n t ∧
  ¬ Isomorphic (molecule s) (molecule t) ∧
  IsMetric (molecule s) (distance (molecule s)) ∧
  IsMetric (molecule t) (distance (molecule t)) ∧
  SameThree (molecule s) (molecule t) (distance (molecule s)) (distance (molecule t))

theorem witness_of_collision {s t : List Cell} {n : Nat} (hs : Shape n s)
    (ht : Shape n t) (hc : Collision s t) : Witness n s t := by
  obtain ⟨ne, d, e, hd, he, same⟩ := hc
  refine ⟨hs, ht, ne, ?_, ?_, ?_⟩
  · intro u hu v hv
    rw [distance_value hd hu hv]
    exact hd u hu v hv
  · intro u hu v hv
    rw [distance_value he hu hv]
    exact he u hu v hv
  · obtain ⟨a,b,c⟩ := terms_at_distance hs.2.2.2.1 hd
    obtain ⟨x,y,z⟩ := terms_at_distance ht.2.2.2.1 he
    unfold SameThree
    rw [a,b,c,x,y,z]
    exact same

end Benzenoid

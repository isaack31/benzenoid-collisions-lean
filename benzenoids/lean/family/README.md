# A pair at every size from eleven rings

**Lean 4.24.0 and Mathlib 4.24.0 · 12 December 2026**

The main theorem is [Benzenoid.Infinite.family_with_matchings](MatchingFamily.lean). Its only input is a natural number h with 11 ≤ h. Taking n = h − 10 gives a positive strip length. For this single pair of explicitly constructed catacondensed benzenoids it proves all of the following.

- Each has h hexagons, 4h + 2 vertices and 5h + 1 edges.
- The graphs are non-isomorphic.
- The full coefficient functions P04, P06 and P13 coincide.
- The first graph has exactly 16,900 more matchings than the second, counting all sizes.
- With a variable x for each unmatched vertex, their unsigned P05 difference equals

  **x² (x¹⁰ + 10x⁸ + 35x⁶ + 51x⁴ + 28x² + 5)²**.

The formula holds in any commutative ring, including a polynomial ring. The cardinality result is an equality of natural numbers. The proof of non-isomorphism already works without the matching calculation. See [every_size](Family.lean) for that version.

## Reproduce the proof

From the repository or archive root with the pinned Lean toolchain, prepare the Mathlib dependencies on the first run.

~~~sh
lake exe cache get Mathlib.Tactic.Ring Mathlib.Tactic.FinCases Mathlib.Data.Fintype.Sum Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.EquivFin Mathlib.Data.Fintype.BigOperators Mathlib.Data.Finset.Powerset Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Ring.Finset
sh benzenoids/lean/check.sh family
~~~

The first command requires network access on a fresh machine. If the dependencies are already built, the second command suffices. The script compiles the project modules into a fresh temporary directory. Look for the full type of `family_with_matchings`, its axiom report and the final line `Verified: family`. [FamilyAudit.lean](FamilyAudit.lean) rejects any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`. The family command requires neither a C++ compiler nor the enumeration data.

## Proof map

### 1. Identify the graph

[Geometry.lean](Geometry.lean) gives exactly the cells of the [manuscript](https://www.alphaxiv.org/abs/2612.distance-polynomials-benzenoid-graphs), Section 3. The wing has axial coordinates (0,0), (0,1), (0,2), (1,−1), (2,−1). The left copy is turned through 180°. The second graph reflects only the right copy. The strip consists of (−j,0) for 1 ≤ j ≤ n. The theorem `mem_cells_iff` states the coordinates explicitly.

[StripDefs.lean](StripDefs.lean) gives each wing twenty private vertices and twenty-five private edges. The strip owns two lanes at columns 0 through 2n and one rung at every even column. Its two terminal rungs are the gates. The type `V n` labels vertices and `E n` labels edges. The flag false is the first graph, true the second. [Bonds.lean](Bonds.lean) rules out loops and duplicate undirected edges. The fields of [Realized](Family.lean) prove that placement is injective, every corner is represented, and adjacency is equivalent in both directions to being a side of one of the cells. Both distances and matchings use this same edge set.

The formal criterion for catacondensation is a distinct cell growth order with exactly one earlier neighbour per new cell. Connectivity and the Euler equality |E| + 1 = |V| + h are also checked. The usual planar interpretation of these criteria is external. The proof does not depend on the numbering used by the standalone finite examples.

### 2. Check shortest paths and distinguish the graphs

[Wing.lean](Wing.lean) verifies the 22-vertex distance table of a single wing, counting its gate. [StripMetric.lean](StripMetric.lean) reduces distances into a wing to that table plus a fixed offset. The strip formula accounts for the two-step detour needed to change lanes at an odd column. [Paths.lean](Paths.lean) proves that each step changes the candidate distance by at most one, and that from each non-source vertex there is a neighbour one step closer. Thus every pair has a walk attaining the stated distance and no shorter walk.

[Noniso.lean](Noniso.lean) uses a local feature. Exactly two vertices have at least three neighbours each of which has at least three neighbours. In each wing this is vertex 5, with neighbours 1, 6 and 10. The two marked vertices lie at distance 2n + 5 before reflection and 2n + 4 afterwards. Any adjacency-preserving and reflecting bijection would preserve those distances. At n = 1 they are 7 and 6.

### 3. Compare every coefficient

[Transport.lean](Transport.lean) supplies separate involutions on vertices and edges. Inside a rearranged wing, each private object is paired with an object whose two gate distances are exchanged. Every distance from a retained source is then preserved. For a vertex pair in opposite wings, [Comparisons.lean](Comparisons.lean) chooses the wing of the vertex nearer its own gate. Within that wing the closer vertex wins every comparison strictly, including the edge comparisons. The inequality uses n ≥ 1, which supplies the two steps needed between gates.

The choice is invariant under the transport, making the map on ordered pairs involutive. For equal radii both the manuscript and the formal proof choose the first vertex of the ordered pair. [Polynomials.lean](Polynomials.lean) defines each unordered coefficient by a strict total rank. The lemma `two_orders` shows that counting the two orders of every distinct pair doubles this coefficient. This allows the proof to use an ordered bijection that may change the rank order. P04 sums distances from a vertex. P06 counts edges with unequal distances to the two sources, taking the minimum over the endpoints. P13 multiplies the two strict preference counts over vertices.

### 4. Count matchings of the same graphs

[MatchSum.lean](MatchSum.lean) defines a matching by pairwise disjoint endpoint sets of selected edges. It proves that the include-or-skip recursion of [MatchWingBase.lean](MatchWingBase.lean) computes the sum over those subsets, with weight z per selected edge and x per uncovered vertex.

[MatchWing.lean](MatchWing.lean) proves the four boundary counts for the actual wing edges. [MatchCell.lean](MatchCell.lean) checks the five new edges in one step. [MatchStrip.lean](MatchStrip.lean) iterates this rule with the side-dependent orientation. [MatchJoin.lean](MatchJoin.lean) closes the last gate and discards conflicting endpoint occupations. [MatchIndex.lean](MatchIndex.lean) verifies that the recursion visits every graph vertex and edge exactly once.

[MatchingFamily.lean](MatchingFamily.lean) now identifies the two subset sums with the states in [Transfer.lean](../Transfer.lean). The lemma `p05_exponents` verifies that a k-edge matching leaves exactly 4n + 42 − 2k vertices uncovered. The same file gives the bivariate identity, the P05 formula above, and the exact cardinality difference.

## Scope, review and precedence

The statement concerns three distance polynomials under [Jäntschi, Mathematics 14 (2026), 3777](https://doi.org/10.3390/math14203777), Table 1 and the supplementary data. P13 uses all unordered pairs. The P05 difference separates the graphs, so they do not refute the nine-polynomial conjecture. The independent computation below the thresholds remains a [separate result](../README.md). Nothing here assumes exhaustive enumeration.

A separate AI reviewer inspected the Lean statements and their definitions, reconstructed the graphs and comparisons for n = 1, 2 and 7, and examined the matching correspondence. These finite checks complement the kernel proof. No human peer review is claimed.

The literature search was updated on 12 December 2026. No earlier proof of this specific family, simultaneous triple equality and matching gap, or Lean formalization of that result was found in the sources checked. This does not establish priority.

- [Dobrynin et al. (2002), §4.1, pp. 264-265, Fig. 8](https://doi.org/10.1023/A:1016290123303) discuss hexagonal systems with equal Wiener index. That invariant is half the derivative of P04 at 1. It does not specify the coefficient distribution.
- [Oz (2023)](https://doi.org/10.46793/match.89-1.223o) studies matching counts in catacondensed systems. The transfer technique has prior art.
- [LeanChem, Acene.lean](https://github.com/Bombatomica64/chem-conj/blob/4c227089fd50a23fee47f2384286af9e714225b6/lean-chem/LeanChem/Hex/Acene.lean#L153) proves the perfect matching count for straight acenes. [Mostar.lean](https://github.com/Bombatomica64/chem-conj/blob/f0b73ab60a376becff1ae3cfd39a20ec7b3d6ebd/lean-chem/LeanChem/Mostar.lean#L110-L118) uses closer-vertex counts in a scalar sum over edges.
- [Gutman1983Polyacene.lean](https://github.com/lacon909-afk/gutman-1983-polyacene-lean/blob/7926b2d710eae0a8da3478b0d3367f3673f1a6de/Gutman1983Polyacene.lean#L763-L767) proves coefficientwise minimality in a face-tree model. It does not give the present equality of three distributions.

The search revisited the title and DOI, citation indexes, arXiv, HAL, zbMATH, Figshare, DataCite, Zenodo, ResearchGate and public GitHub repositories. Queries included `catacondensed benzenoids same inner dual`, `matching polynomials Hosoya index difference`, `distance degree sequence` and `benzenoid language:Lean`. The zbMATH search did not recover even the source DOI. Code search and sampled branches, releases and commit histories were incomplete. Recent deposits or work under other names may have been missed.

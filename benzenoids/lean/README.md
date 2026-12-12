# Lean proofs for benzenoid collisions

**Lean 4.24.0 · 12 December 2026**

[The infinite family](family/README.md) is verified for **every ring count h ≥ 11**, including the exact gap of 16,900 matchings. The combined theorem is [family_with_matchings](family/MatchingFamily.lean). The earlier [finite theorems](Results.lean) check the concrete pairs at 9, 10 and 11 rings directly from their cells.

Run any of these commands from the repository root. The default checks the finite witnesses with Lean's standard library. The family check needs the pinned Mathlib 4.24.0, with [first-run instructions](family/README.md#reproduce-the-proof). Each command builds the proof modules in an empty temporary directory and fails on a failed check.

~~~sh
sh benzenoids/lean/check.sh
sh benzenoids/lean/check.sh family
sh benzenoids/lean/check.sh scores
sh benzenoids/lean/check.sh transfer
sh benzenoids/lean/check.sh all
~~~

The scores option uses Python 3.10+ and C++17. The transfer option checks the four-state algebra alone. The family option also proves the graph interpretation. The final command runs all checks. To compare the supplied finite files byte for byte with their regeneration from the manuscript's Python examples, run `python3 benzenoids/lean/certificates.py`.

## What is proved

| Lean declaration | Exact scope |
|---|---|
| [Benzenoid.Infinite.every_size](family/Family.lean) | For every h ≥ 11 the two explicitly placed graphs have h cells each, tree growth, distinct isomorphism types and identical P04, P06 and P13 coefficient functions. |
| [Benzenoid.Matching.actual_weighted_gap](family/MatchingFamily.lean) | The bivariate difference holds for the sum over all actual matchings of the two graphs. |
| [Benzenoid.Infinite.family_with_matchings](family/MatchingFamily.lean) | For that same pair, also proves the unsigned P05 formula and the 16,900 difference in cardinalities. |
| [Benzenoid.nine](Results.lean) | Two explicit nine-cell lists satisfy the shape conditions. Their graphs are non-isomorphic and have equal P04, P06 and P13 at every exponent. |
| [Benzenoid.ten](Results.lean) | The same statement for the two ten-cell lists. |
| [Benzenoid.eleven](Results.lean) | The same statement for the two eleven-cell lists. Each also admits the exhibited order with exactly one earlier neighbour per new cell. |
| [Benzenoid.finite_witnesses](Results.lean) | Combines all three existence results. |
| [Benzenoid.Transfer.p05_gap and count_gap](Transfer.lean) | The algebraic four-state construction has the stated polynomial gap and its evaluation differs by 16,900 for every strip length. |
| [Benzenoid.Records.distinct1 through distinct10](records.py) | The supplied score lists have the expected lengths and no repetitions within each layer. This is a separate arithmetic check, conditional on the input records for its graph interpretation. |

### Finite graph proof

The files [Benz9](Benz9.lean), [Benz10](Benz10.lean) and [Benz11](Benz11.lean) contain the cell lists and computational certificates. The only mathematical inputs for each example are its two lists of cells. Their order differs from the paper to exhibit growth. The generated numerical data have no trusted status.

1. [Benzenoid.lean](Benzenoid.lean) maps the axial centre (x,y) to (2x+y,3y) in scaled Cartesian coordinates, identifies coincident corners and keeps each undirected side once. Lean checks the exact graph, distinct cells, connectivity by cell growth, valid edge indices, no loops or duplicate bonds, and the count |E| + 1 = |V| + h. This is the Euler criterion for a connected polyhex with no extra bounded face. The planar interpretation by Euler's formula is external to this development.
2. Each proposed distance occupies six bits. For each source Lean checks zero at the source, a difference of at most one across every edge, and a predecessor of distance one less at each other vertex. The first two conditions give a lower bound for all walks. Following predecessors gives a walk attaining it. [Distances.lean](Distances.lean) replaces every certificate entry used in a polynomial by the ordinary shortest-walk length. The public theorem also rules out unreachable pairs.
3. P04 uses one sum of distances per vertex. P06 and P13 use every unordered pair exactly once, with the smaller index second. P06 counts edges at unequal distances, taking the nearer endpoint for distance to an edge. P13 multiplies the two strict preference counts over vertices. A polynomial is represented by its list of monomial exponents with repetitions. `CoeffEq` quantifies over **all** natural exponents. The radix steps only exhibit permutations, so no numerical cut-off is assumed.
4. Vertex relabelling is a permutation of the finite vertex set preserving and reflecting adjacency. Lean proves that such a relabelling preserves the multiset of counts of walks of each length starting at each vertex. For six steps the first graph has a starting vertex with 443 walks at h = 9 and h = 10, or 327 at h = 11. The second graph has no such vertex. Vertices and edges may repeat along a walk.

[GraphAudit.lean](GraphAudit.lean) prints the public types, their definitions and their transitive axioms. The only allowed foundations are `propext`, `Classical.choice` and `Quot.sound`. All finite reductions use `decide +kernel`. No Python oracle, compiled-code equality axiom or added postulate is needed for these three witnesses.

### Scope of the other checks

**Lower bounds.** The independent C++ census sends one record per simply connected shape at h = 1 through 8, then per catacondensed shape at h = 9 and 10. The layer sizes are 1, 1, 3, 7, 22, 81, 331, 1,435, 1,489 and 5,572. Each record contains the P04 exponents and the sum of the P13 exponents. [Scores.lean](Scores.lean) computes a score with the sum of cubed transmissions in the high field and the supplied P13 sum in the low 20 bits. Identical polynomials force identical scores. Lean verifies the 8,942 supplied records by length and strict order of the scores. Completeness of the enumeration, shape identification and the correspondence of records to graphs still depend on C++ and the packing script. **Minimality has not been proved end to end in Lean.**

**Infinite family.** The [proof guide](family/README.md) explains the geometric realization, shortest paths, marker vertices, coefficient transport and the link from edge subsets to the four-state transfer. The argument does not require the census. The formal geometry uses tree growth and Euler's equality. Its planar interpretation is explained in the guide. The [axiom audit](family/FamilyAudit.lean) checks the transitive dependencies of the combined theorem and its main supporting results.

## Reference, review and precedence

[Jäntschi, Mathematics 14 (2026), 3777](https://doi.org/10.3390/math14203777), Table 1 p. 2 and §4.3 p. 5. The [18 October and 25 October versions](https://www.mdpi.com/2227-7390/14/20/3777/notes) agree on the relevant definitions and conjecture. The convention for P06 reproduces the [original supplementary data](https://mdpi-res.com/d_attachment/mathematics/mathematics-14-03777/article_deploy/mathematics-14-03777-s001.zip). The edge-only expression on p. 4 differs from the all-pairs P13. The full conjecture involves nine polynomials and is not settled by these examples.

Separate AI-assisted reviews reconstructed the six graphs, their distance tables and walk witnesses and checked the proof's scope. No human peer review is claimed. On 11 December 2026 a follow-up to the [literature check](../README.md) found no earlier Lean formalization of this precise three-polynomial witness statement in the sources consulted. The [DeepMind Szeged formalization](https://github.com/google-deepmind/formal-conjectures/blob/fd5c0ab5d1a77c2dfc6bd1102e40a350e6a02965/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/SzegedIndex.lean#L27-L47) sums over edges, while [FormalChem](https://github.com/FormalChem/FormalChem/pull/29) treats a Clar polynomial. The search used the source title and DOI, `benzenoid extension:lean`, `catacondensed extension:lean` and combinations with Lean 4 on public repositories and scholarly indexes. Coverage of recent deposits, code, branches and releases is incomplete. No priority claim is made.

The [12 December update](family/README.md#scope-review-and-precedence) covers the infinite family, related Lean work and the separate AI review of the unbounded proof.

# Benzenoid collisions in Lean 4

[![Reproduce the proofs](https://github.com/isaack31/benzenoid-collisions-lean/actions/workflows/check.yml/badge.svg)](https://github.com/isaack31/benzenoid-collisions-lean/actions/workflows/check.yml)

**[Simultaneous collisions of three distance polynomials on benzenoid graphs](https://www.alphaxiv.org/abs/2612.distance-polynomials-benzenoid-graphs)**
Emile BUNEL HORRIERE · Preprint · 12 December 2026

For every number of hexagons $h \ge 11$, two non-isomorphic catacondensed benzenoids have exactly the same three distance polynomials $P_{04}, P_{06}, P_{13}$. The first graph has exactly **16,900 more matchings** than the second. Both statements concern the same explicit pair.

[**Main theorem**](benzenoids/lean/family/MatchingFamily.lean#L112) · [Proof guide](benzenoids/lean/family/README.md) · [Axiom audit](benzenoids/lean/family/FamilyAudit.lean) · [Finite witnesses](benzenoids/lean/Results.lean)

## Reproduce the result

Install [Lean via elan](https://lean-lang.org/install/) and Git. From a POSIX shell, run

```sh
git clone https://github.com/isaack31/benzenoid-collisions-lean.git
cd benzenoid-collisions-lean
sh fetch-mathlib.sh
sh benzenoids/lean/check.sh family
```

The first run downloads Lean 4.24.0 and the pinned Mathlib dependencies. The last command builds the proof modules in an empty temporary directory. Look for `Benzenoid.Infinite.family_with_matchings` and the final line `Verified: family`. The axiom audit fails if any of the checked declarations depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound`.

For editor support, run `lake build` after fetching Mathlib. For a smaller check using only the Lean standard library, run `sh benzenoids/lean/check.sh graphs`. It verifies the examples with 9, 10 and 11 hexagons.

## What is checked

| Result | Verification |
| --- | --- |
| Explicit graph realizations, distances, non-isomorphism and equality of all coefficients for every $h \ge 11$ | [Lean](benzenoids/lean/family/Family.lean) |
| The unsigned matching polynomial difference and total matching gap | [Lean](benzenoids/lean/family/MatchingFamily.lean) |
| Small examples at 9, 10 and 11 hexagons | [Lean](benzenoids/lean/Results.lean) |
| Minimum sizes 9 and 11, and separation by the pair $P_{13},P_{05}$ through 11 hexagons | [Two C++ enumerations and Python checks](benzenoids/README.md) |

The two unsigned matching polynomials differ by

$$x^2(x^{10}+10x^8+35x^6+51x^4+28x^2+5)^2.$$

At $x=1$ the difference is $130^2=16{,}900$. In particular, $P_{05}$ separates this pair. [Jäntschi's Conjecture 1](https://doi.org/10.3390/math14203777) asks whether **nine** polynomials together distinguish the graphs. That question lies beyond the three-polynomial theorem here.

## Run all checks

The extended checks require Python 3.10+ and a C++17 compiler. Run these commands from the repository root after setting up Mathlib.

```sh
python3 benzenoids/lean/certificates.py
sh benzenoids/lean/check.sh all
sh benzenoids/check.sh
```

The first command regenerates the proposed finite certificates and compares them with the committed Lean files. Lean checks the certificates and the arithmetic of the supplied records. The completeness of the enumeration remains external to Lean. The [verification notes](benzenoids/lean/README.md) give the precise boundary.

## Attribution

The author directed the project and requested the Lean formalization. AI agents using OpenAI Codex and GPT-6.3 Astra developed the construction, proofs, programs and formalization and drafted the manuscript. The linked paper is a preprint. The repository records computational checks and makes no claim of independent human peer review.

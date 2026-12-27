# Lean coverage of the preprint

**The general case of Theorem 1.1 is open in Lean.** Equation (2) asks for one pair of constants for both fields, chosen before all tensor formats. In `Cutwise`, the approximant may depend on the cut. In `AllCuts`, a single array must meet every rank bound. The error budget is a sum of squared absolute values.

The [audit file](checks/Verify.lean) prints the definitions, theorem types and axiom dependencies. Its type check of the full target records the quantifiers only. All names below are in the `SimApprox` namespace.

## What can be used directly

- [Rank one](SimApprox/RankOne.lean) proves `rank_one_real_complex` with $N=K=1$ for every format. The stronger `simultaneous_rank_one` takes singleton witnesses with individual squared budgets. It returns one tensor satisfying all cuts and a bound by the sum of the budgets, even for unnormalized inputs.
- [Endpoints](SimApprox/Endpoints.lean) handles zero error at every rank. [Reindexing](SimApprox/Cut/Reindex.lean) identifies matrix and array witnesses. [Local projection](SimApprox/Cut/Local.lean) preserves each cutwise budget and makes every singleton rank at most $n$, with squared error at most $d$ times the budget.
- [The sequential form](SimApprox/Scale/Reduction.lean) and [the active rank criterion](SimApprox/Extract/Gap.lean) are each equivalent to the full common-constant target for positive $n$. In the second criterion one must still construct approximants for $2\le r\le n$ from negligible errors at rank $r$ and a power lower bound at rank $r-1$. The projected tensors are in the original coordinate spaces.
- [Block contractions](SimApprox/Cut/UniformBlock.lean) and [polynomial lifting](SimApprox/Poly/Complex.lean) prove Lemmas 2.1 and 3.1. The lower bound in Lemma 2.1 is squared in Lean.
- [Words](SimApprox/Core/Words.lean) and [exact reconstruction](SimApprox/Core/ExactRank.lean) give the algebraic implication from the ranks of (12) to every flattening of (13). The generators must commute, each site matrix must belong to the generated algebra and the absorbed matrix must be an invertible member of that algebra.

## Boundaries of the partial results

The compressed estimate in B05 handles arbitrary column counts after the row factors have been compressed. The proof still needs to form the balanced blocks, transport the smaller cuts through the compression and lift the result. B09 still needs a small reference cut and the well-conditioned factorization in (5). B12 takes triangularization data as input for the second correction. B18 covers the real sign functional on unit vectors. Applying it to the product model and bounding the inverse are separate steps.

In B19 the error estimate still needs the two word maps from (11). In B21 the bounded word matrices can be repaired on one subsequence with commutation and fixed polynomial constraints. Real descent is proved when the boundary matrices and generators are real. Encoding the full system, reconstructing the sites and controlling the perturbation of all long products remain open.

## Coverage by proof step

A proved row refers to the indicated step. Several steps can share a paper label.

| ID | Paper | TeX label | Module or planned module | Status |
|---|---|---|---|---|
| B00 | 1 (2) | `eq:interface` | [SimApprox.Basic](SimApprox/Basic.lean) | definitions checked |
| B01 | 1 (2) | `eq:interface` | [SimApprox.Endpoints](SimApprox/Endpoints.lean) | proved |
| B02 | 1 (2) | `eq:interface` | [Reindex](SimApprox/Cut/Reindex.lean), [AxisMap](SimApprox/Cut/AxisMap.lean) | proved |
| B03 | 3 (4) | `eq:scale` | [Subseq](SimApprox/Scale/Subseq.lean), [Bounds](SimApprox/Scale/Bounds.lean), [Uniform](SimApprox/Scale/Uniform.lean) | proved |
| B04 | 2.1 | `lem:block` | [Contraction](SimApprox/Cut/Contraction.lean), [Uniform](SimApprox/Cut/Uniform.lean), [BlockCompression](SimApprox/Cut/BlockCompression.lean), [UniformBlock](SimApprox/Cut/UniformBlock.lean) | proved |
| B05 | 2.2 | `prop:small` | [SmallSide](SimApprox/Cut/SmallSide.lean), [BlockStep](SimApprox/Cut/BlockStep.lean), [RankDrop](SimApprox/Cut/RankDrop.lean), [Compressed](SimApprox/Cut/Compressed.lean), [MoveBlock](SimApprox/Cut/MoveBlock.lean) | compressed estimate and recurrence proved |
| B06 | 3.1 | `lem:lift` | [PseudoDiv](SimApprox/Poly/PseudoDiv.lean) | proved |
| B07 | 3.1 | `lem:lift` | [OneRoot](SimApprox/Poly/OneRoot.lean) | proved |
| B08 | 3.1 | `lem:lift` | [Minimal](SimApprox/Poly/Minimal.lean), [ScaleEval](SimApprox/Poly/ScaleEval.lean), [Lift](SimApprox/Poly/Lift.lean), [Complex](SimApprox/Poly/Complex.lean) | proved |
| B09 | 4.1 (5) | `eq:ref` | [Projection](SimApprox/Cut/Projection.lean), [Local](SimApprox/Cut/Local.lean), [Gap](SimApprox/Extract/Gap.lean) | projections and rank selection proved |
| B10 | 4.1 | `lem:slice` | `SimApprox.Extract.Slices` | open |
| B11 | 4.2 | `lem:repeat` | `SimApprox.Extract.Groups` | open |
| B12 | 5 (6) | `eq:primary` | [MatrixSystem](SimApprox/Poly/MatrixSystem.lean), [Triangular](SimApprox/Poly/Triangular.lean) | two corrections and grouping proved |
| B13 | 5.1 | `lem:primary` | `SimApprox.Algebra.Primary` | open |
| B14 | 5 (7) | `eq:norm` | `SimApprox.Algebra.Normalize` | open |
| B15 | 6.1 | `lem:products` | `SimApprox.Products.Bound` | open |
| B16 | 6.2 | `lem:project` | `SimApprox.Products.Project` | open |
| B17 | 7.1 (11) | `eq:word` | [Words](SimApprox/Core/Words.lean) | proved |
| B18 | 7.1 | `lem:sign` | [Signs](SimApprox/Core/Signs.lean) | sign estimate proved |
| B19 | 7.2 | `lem:read` | [Readout](SimApprox/Core/Readout.lean) | partial readout estimates |
| B20 | 7 (13) | `eq:final` | [ExactRank](SimApprox/Core/ExactRank.lean) | proved |
| B21 | 7 (12) | `eq:core` | [Stability](SimApprox/Poly/Stability.lean), [Minors](SimApprox/Core/Minors.lean), [Repair](SimApprox/Core/Repair.lean), [Kernel](SimApprox/Core/Kernel.lean), [Real](SimApprox/Core/Real.lean) | finite rank constraints proved |
| B22 | 7 (13) | `eq:final` | [Reduction](SimApprox/Scale/Reduction.lean), [RankOne](SimApprox/RankOne.lean) | sequential criterion and rank one proved |
| B23 | 1.1 | `thm:main` | `Solution` | open |
| C01 | 8.1 | `cor:local` | `SimApprox.Corollaries` | paper-only |
| S01 | S1.2 | `lem:list` | `SimApprox.Supplement.List` | paper-only |
| S02 | S2.1 | `lem:intersection` | `SimApprox.Supplement.Intersection` | paper-only |
| S03 | S3.1 | `lem:entropy` | `SimApprox.Supplement.Entropy` | paper-only |
| S04 | S1.1 | `thm:tests` | `SimApprox.Supplement.Tests` | paper-only |
| S05 | S4.1 | `prop:lower` | `SimApprox.Supplement.Lower` | paper-only |

The singular-value formula, the passage from abstract Hilbert spaces to coordinates, the corollary and the supplement remain outside the current proofs.

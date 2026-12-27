# Lean proofs of the preprint and supplement

All 17 numbered results have Lean proofs. The tables give entry points in the `SimApprox` namespace. Each link goes to the declaration in this revision. Some proofs use several declarations.

## Reading the main theorem

For each positive integer $n$, the proof chooses a positive integer $N$ and a real $K>0$ before choosing the field, the number of factors or their dimensions. In [`Cutwise`](SimApprox/Basic.lean) each cut may use its own witness. In `AllCuts` a single tensor over the input field must satisfy every rank bound. The budget is the sum of squared absolute values, including in the complex case. For the distance form the constant is $C=K^{1/(2N)}$.

## [Main paper](paper/main.pdf)

| Result | Lean declarations | Scope |
|---|---|---|
| Theorem 1.1 | [`main_metric`](SimApprox/Main.lean#L47), [`main_real_complex`](SimApprox/Main.lean#L41), [`simultaneous_iff_metric`](SimApprox/MetricClaim.lean#L53) | The distance bound (1) and the squared coordinate form (2), with the same constants for both fields. |
| Lemma 2.1 | [`uniform_block`](SimApprox/Cut/UniformBlock.lean#L148) | A product contraction on a designated block. The uniform lower bound uses squared norms. |
| Proposition 2.2 | [`small_sides_distance`](SimApprox/Distance.lean#L164) | The small-side estimate for arbitrary local dimensions. |
| Lemma 3.1 | [`lift_fixed_system`](SimApprox/Poly/Lift.lean#L146), [`lift_complex_system`](SimApprox/Poly/Complex.lean#L123) | A fixed system on a subsequence, including complex coordinates and conjugation. |
| Lemma 4.1 | [`reference_slices_moorePenrose`](SimApprox/Products/MoorePenrose.lean#L121), [`sliceStack_singularValue`](SimApprox/Products/SliceSpectra.lean#L56) | The Moore–Penrose formula and uniform bounds for slices and commutators. |
| Lemma 4.2 | [`reference_repeated_spans`](SimApprox/Extract/SliceGenerators.lean#L65) | On a subsequence, disjoint supports allow each generator to be read repeatedly. |
| Lemma 5.1 | [`repair_primary`](SimApprox/Algebra/Decomposition.lean#L39), [`PrimaryDecomposition.range_eq_joint`](SimApprox/Algebra/JointSpaces.lean#L105) | Commuting generators, the primary decomposition and conjugation symmetry. |
| Lemma 6.1 | [`Products.recomputed_products`](SimApprox/Products/Recompute.lean#L101), [`Products.uniform_products`](SimApprox/Products/Uniform.lean#L125) | Uniform Frobenius bounds and stability under recomputing the normalized products. |
| Lemma 6.2 | [`Products.simultaneous_fitted`](SimApprox/Products/Fitted.lean#L20), [`Products.normalized_coefficient_real`](SimApprox/Products/Real.lean#L102) | One coefficient array for all the sites. The real case follows by conjugation. |
| Lemma 7.1 | [`Products.joint_contraction`](SimApprox/Products/JointBounds.lean#L110), [`Products.Sites.jointMatrix_mem`](SimApprox/Products/JointBounds.lean#L31) | A common functional with an invertible contraction and a moderate inverse. |
| Lemma 7.2 | [`normalized_joint_readout`](SimApprox/Core/JointReadout.lean#L91) | Both word maps and one error estimate for every exceptional cut. |
| Corollary 8.1 | [`main_local`](SimApprox/Main.lean#L52) | Simultaneous approximation using only errors on small sides. |

## [Testing supplement](paper/supplement.pdf)

| Result | Lean declarations | Scope |
|---|---|---|
| Theorem S1.1 | [`main_tests`](SimApprox/Main.lean#L57), [`main_distinct_tests`](SimApprox/Main.lean#L70) | One test list for both fields, for every format. The second declaration removes trivial cuts and repetitions up to complementation. |
| Lemma S1.2 | [`test_list`](SimApprox/Supplement/List.lean#L245) | An input-independent list with the stated length and incidence condition (F). |
| Lemma S2.1 | [`cap_intersection`](SimApprox/Supplement/CapIntersection.lean#L98), [`intersection_linear`](SimApprox/Supplement/CapIntersection.lean#L75) | The printed rank budget $4uv^2$ follows by monotonicity from the stronger $4uv$ estimate. |
| Lemma S3.1 | [`entropy_cover`](SimApprox/Supplement/Entropy.lean#L29), [`finiteEntropy_upper`](SimApprox/Supplement/Entropy.lean#L153) | The covering inequality and the entropy bound in terms of the singular-value tail. |
| Proposition S4.1 | [`fixed_tests_lower`](SimApprox/Supplement/Lower.lean#L152) | The lower bound for fixed tests when every local dimension is at least two and $d$ satisfies the stated threshold. |

## Additional statements and proof steps

| Location | Statement | Lean declarations |
|---|---|---|
| §1 | Hilbert coordinates and Schmidt rank | [`tensorCoordinates_invariant`](SimApprox/Hilbert.lean#L166), [`tensor_schmidt_iff`](SimApprox/Hilbert.lean#L192) |
| §1 | Distances, singular values and the best approximation | [`rankDistance_attained`](SimApprox/Distance.lean#L60), [`rankDistance_lipschitz`](SimApprox/Distance.lean#L75), [`maxError_lipschitz`](SimApprox/Distance.lean#L97), [`best_approximation`](SimApprox/Singular/Best.lean#L17), [`cutError_singular_tail`](SimApprox/Singular/Best.lean#L33) |
| §1 | Homogeneous and interpolated bounds | [`MetricClaim.homogeneous`](SimApprox/MetricClaim.lean#L103), [`MetricClaim.interpolate`](SimApprox/MetricClaim.lean#L126) |
| §1 | The four-axis prefix obstruction | [`bellPairs_prefix_ranks`](SimApprox/Obstruction.lean#L38), [`bellPairs_cross`](SimApprox/Obstruction.lean#L90), [`bellPairs_jointError`](SimApprox/Obstruction.lean#L175) |
| §3 | Sequential criterion and scale conventions | [`simultaneous_iff_sequential`](SimApprox/Scale/Reduction.lean#L136), [`scale_dichotomy`](SimApprox/Scale/Subseq.lean#L94), [`uniformSmall_iff_isLittleO_rpow`](SimApprox/Products/ScalePowers.lean#L44) |
| §4, (5) | Projection, active rank and reference cut | [`project_cutwise`](SimApprox/Cut/Local.lean#L149), [`select_active_rank`](SimApprox/Extract/Gap.lean#L26), [`reference_cut`](SimApprox/Extract/Reference.lean#L56) |
| §5, (6)–(7) | Primary components and normalization | [`merge_characters`](SimApprox/Algebra/Merge.lean#L48), [`uniform_normalization`](SimApprox/Algebra/SiteBounds.lean#L107), [`IsPrimarySystem.radical_pow_eq_bot`](SimApprox/Algebra/Radical.lean#L164) |
| §7, (11) | Words and the two disjoint groups | [`words_span`](SimApprox/Core/Words.lean#L118), [`hasWordReadout_pivots`](SimApprox/Core/PivotReadout.lean#L106), [`two_sided_site_readout`](SimApprox/Core/SiteReadout.lean#L158) |
| §7, (12) | Commutation alone allows rank at least five | [`CommutingExample.commuting`](SimApprox/Products/CommutingExample.lean#L43), [`CommutingExample.kernel_rank`](SimApprox/Products/CommutingExample.lean#L116), [`CommutingExample.siteCut_rank`](SimApprox/Products/CommutingExample.lean#L141) |
| §7, (12) | Repair all polynomial constraints and recover the projections and characters | [`CoreTuple.repair_cuts`](SimApprox/Core/RepairCuts.lean#L28), [`primary_pair_separator`](SimApprox/Core/Recovered.lean#L24), [`PrimaryDecomposition.character_eval`](SimApprox/Core/Character.lean#L181) |
| §7, (13) | One exact tensor, reconstruction error and return to the original field | [`exact_rank`](SimApprox/Core/ExactRank.lean#L211), [`reconstruct_after_repair`](SimApprox/Finish/RepairedProduct.lean#L61), [`finish_readout`](SimApprox/Finish/Readout.lean#L19), [`assemble_pivots`](SimApprox/Finish/Assemble.lean#L58), [`reference_claim`](SimApprox/Main.lean#L16) |
| §8 | Rank one with separate singleton error budgets | [`simultaneous_rank_one`](SimApprox/RankOne.lean#L35), [`rank_one_real_complex`](SimApprox/RankOne.lean#L50) |
| §S1 | Distinct measurements and the marked sampling list | [`distinct_test_list`](SimApprox/Supplement/Distinct.lean#L40) |
| §S2 | Compress the dimensions by iterated intersections | [`testCondition.singleton_error`](SimApprox/Supplement/Intersection.lean#L104), [`testCondition.compress`](SimApprox/Supplement/Intersection.lean#L183) |
| §S3 | Complexification and finite-dimensional strong subadditivity | [`spectralEntropy_complexify`](SimApprox/Entropy/Complexification.lean#L103), [`strong_subadditivity`](SimApprox/Entropy/Strong.lean#L84), [`cut_strong_subadditivity`](SimApprox/Entropy/Regroup.lean#L30) |
| §S4 | Failure of the two separation conditions to suffice for higher ranks | [`FourAxis.ranks`](SimApprox/Supplement/Counterexample.lean#L131), [`FourAxis.rank_increment`](SimApprox/Supplement/Counterexample.lean#L174), [`rank_two_counterexample`](SimApprox/Supplement/Counterexample.lean#L189) |

## Verification

The [audit](checks/Verify.lean) lists the definitions, theorem types and axiom dependencies. The proof library and [Solution](Solution.lean) use only `propext`, `Classical.choice` and `Quot.sound`. The [comparison configuration](comparator.json) selects just Theorem 1.1 in the form of (2), [`simultaneous_approximation`](Solution.lean#L6). The separate [Challenge](Challenge.lean) repeats the definitions and intentionally leaves that one statement as a placeholder. The proof library never imports the challenge.

See the [build instructions](README.md#lean-development) and [project metadata](formalization.yaml).

module

import Solution

-- Input and output quantifiers of the coordinate statement.
#print SimApprox.FullIdx
#print SimApprox.Coord
#print SimApprox.Arr
#print SimApprox.flat
#print SimApprox.sqF
#print SimApprox.AllCuts
#print SimApprox.Cutwise
#print SimApprox.FieldClaim

-- Both instances must elaborate with the very same N and K.
#check ∀ n : ℕ, 1 ≤ n → ∃ (N : ℕ) (K : ℝ), 1 ≤ N ∧ 0 < K ∧
  SimApprox.FieldClaim ℝ n N K ∧ SimApprox.FieldClaim ℂ n N K

#print axioms SimApprox.FullIdx
#print axioms SimApprox.Coord
#print axioms SimApprox.Arr
#print axioms SimApprox.flat
#print axioms SimApprox.sqF
#print axioms SimApprox.AllCuts
#print axioms SimApprox.Cutwise
#print axioms SimApprox.FieldClaim

-- SimApprox/Endpoints.lean
#check SimApprox.sqF_nonneg
#print axioms SimApprox.sqF_nonneg
#check SimApprox.sqF_eq_zero
#print axioms SimApprox.sqF_eq_zero
#check SimApprox.exact_iff
#print axioms SimApprox.exact_iff
#check SimApprox.zero_budget
#print axioms SimApprox.zero_budget
#check SimApprox.cutwise_mono
#print axioms SimApprox.cutwise_mono

-- SimApprox/Cut/Reindex.lean
#check SimApprox.split_equiv
#print axioms SimApprox.split_equiv
#check SimApprox.splitUnion
#print axioms SimApprox.splitUnion
#check SimApprox.splitUnion_split
#print axioms SimApprox.splitUnion_split
#check SimApprox.flat_apply_split
#print axioms SimApprox.flat_apply_split
#check SimApprox.flatEquiv
#print axioms SimApprox.flatEquiv
#check SimApprox.coordCongr
#print axioms SimApprox.coordCongr
#check SimApprox.flat_compl
#print axioms SimApprox.flat_compl
#check SimApprox.rank_flat_compl
#print axioms SimApprox.rank_flat_compl
#check SimApprox.card_coord_empty
#print axioms SimApprox.card_coord_empty
#check SimApprox.rank_flat_empty
#print axioms SimApprox.rank_flat_empty
#check SimApprox.rank_flat_univ
#print axioms SimApprox.rank_flat_univ
#check SimApprox.sum_star_mul_flat
#print axioms SimApprox.sum_star_mul_flat
#check SimApprox.sqF_eq_sum_flat
#print axioms SimApprox.sqF_eq_sum_flat
#check SimApprox.sqF_sub_eq_sum_flat
#print axioms SimApprox.sqF_sub_eq_sum_flat
#check SimApprox.cutwise_iff_matrix
#print axioms SimApprox.cutwise_iff_matrix

-- SimApprox/Cut/AxisMap.lean
#check SimApprox.mapAxes
#print axioms SimApprox.mapAxes
#check SimApprox.blockMap
#print axioms SimApprox.blockMap
#check SimApprox.blockMap_split
#print axioms SimApprox.blockMap_split
#check SimApprox.flat_mapAxes
#print axioms SimApprox.flat_mapAxes
#check SimApprox.rank_flat_mapAxes
#print axioms SimApprox.rank_flat_mapAxes
#check SimApprox.AllCuts.mapAxes
#print axioms SimApprox.AllCuts.mapAxes

-- SimApprox/Scale/Subseq.lean
#print SimApprox.IsScale
#print axioms SimApprox.IsScale
#print SimApprox.Small
#print axioms SimApprox.Small
#print SimApprox.Moderate
#print axioms SimApprox.Moderate
#print SimApprox.Apart
#print axioms SimApprox.Apart
#check SimApprox.IsScale.subseq
#print axioms SimApprox.IsScale.subseq
#check SimApprox.Small.subseq
#print axioms SimApprox.Small.subseq
#check SimApprox.Moderate.subseq
#print axioms SimApprox.Moderate.subseq
#check SimApprox.Apart.subseq
#print axioms SimApprox.Apart.subseq
#check SimApprox.IsScale.eventually_lt_one
#print axioms SimApprox.IsScale.eventually_lt_one
#check SimApprox.small_of_growing_power
#print axioms SimApprox.small_of_growing_power
#check SimApprox.IsScale.small_pow_add_two
#print axioms SimApprox.IsScale.small_pow_add_two
#check SimApprox.Apart.not_small
#print axioms SimApprox.Apart.not_small
#check SimApprox.IsScale.not_small
#print axioms SimApprox.IsScale.not_small
#check SimApprox.apart_subseq_of_not_small
#print axioms SimApprox.apart_subseq_of_not_small
#check SimApprox.small_subseq_of_not_apart
#print axioms SimApprox.small_subseq_of_not_apart
#check SimApprox.scale_dichotomy
#print axioms SimApprox.scale_dichotomy
#check SimApprox.finite_scale_dichotomy
#print axioms SimApprox.finite_scale_dichotomy
#check SimApprox.stabilize_finite
#print axioms SimApprox.stabilize_finite

-- SimApprox/Scale/Bounds.lean
#check SimApprox.Small.mono
#print axioms SimApprox.Small.mono
#check SimApprox.Small.tendsto
#print axioms SimApprox.Small.tendsto
#check SimApprox.Small.moderate
#print axioms SimApprox.Small.moderate
#check SimApprox.small_zero
#print axioms SimApprox.small_zero
#check SimApprox.moderate_const
#print axioms SimApprox.moderate_const
#check SimApprox.Moderate.mono
#print axioms SimApprox.Moderate.mono
#check SimApprox.Moderate.mul
#print axioms SimApprox.Moderate.mul
#check SimApprox.Moderate.pow
#print axioms SimApprox.Moderate.pow
#check SimApprox.IsScale.eventually_half
#print axioms SimApprox.IsScale.eventually_half
#check SimApprox.Small.add
#print axioms SimApprox.Small.add
#check SimApprox.Small.neg
#print axioms SimApprox.Small.neg
#check SimApprox.Small.sub
#print axioms SimApprox.Small.sub
#check SimApprox.Moderate.add
#print axioms SimApprox.Moderate.add
#check SimApprox.Moderate.neg
#print axioms SimApprox.Moderate.neg
#check SimApprox.Moderate.sub
#print axioms SimApprox.Moderate.sub
#check SimApprox.Small.mul_moderate
#print axioms SimApprox.Small.mul_moderate
#check SimApprox.Small.sqrt
#print axioms SimApprox.Small.sqrt
#check SimApprox.Moderate.sqrt
#print axioms SimApprox.Moderate.sqrt
#check SimApprox.Apart.eventually_ne
#print axioms SimApprox.Apart.eventually_ne
#check SimApprox.Apart.moderate_inv
#print axioms SimApprox.Apart.moderate_inv
#check SimApprox.Apart.perturb
#print axioms SimApprox.Apart.perturb

-- SimApprox/Scale/Uniform.lean
#print SimApprox.UniformSmall
#print axioms SimApprox.UniformSmall
#check SimApprox.UniformSmall.subseq
#print axioms SimApprox.UniformSmall.subseq
#print SimApprox.maxAbs
#print axioms SimApprox.maxAbs
#check SimApprox.maxAbs_nonneg
#print axioms SimApprox.maxAbs_nonneg
#check SimApprox.le_maxAbs
#print axioms SimApprox.le_maxAbs
#check SimApprox.uniformSmall_iff_maxAbs
#print axioms SimApprox.uniformSmall_iff_maxAbs
#check SimApprox.UniformSmall.sum
#print axioms SimApprox.UniformSmall.sum
#check SimApprox.small_finite_sum
#print axioms SimApprox.small_finite_sum

-- SimApprox/Cut/Contraction.lean
#check SimApprox.exists_separating_axes
#print axioms SimApprox.exists_separating_axes
#check SimApprox.exists_injective_projection
#print axioms SimApprox.exists_injective_projection
#check SimApprox.exists_axis_weights
#print axioms SimApprox.exists_axis_weights
#check SimApprox.exists_pivot_rows
#print axioms SimApprox.exists_pivot_rows
#print SimApprox.productContract
#print axioms SimApprox.productContract
#check SimApprox.productContract_apply
#print axioms SimApprox.productContract_apply
#check SimApprox.exists_weighted_contraction
#print axioms SimApprox.exists_weighted_contraction
#check SimApprox.exists_injective_contraction
#print axioms SimApprox.exists_injective_contraction

-- SimApprox/Cut/Uniform.lean
#check SimApprox.uniform_coordinate_lower
#print axioms SimApprox.uniform_coordinate_lower
#check SimApprox.uniform_block_fixed
#print axioms SimApprox.uniform_block_fixed

-- SimApprox/Cut/BlockCompression.lean
#check SimApprox.exists_slice_space
#print axioms SimApprox.exists_slice_space
#check SimApprox.exists_coordinate_isometry
#print axioms SimApprox.exists_coordinate_isometry
#check SimApprox.transfer_block_lower
#print axioms SimApprox.transfer_block_lower

-- SimApprox/Cut/UniformBlock.lean
#print SimApprox.BlockLowerBound
#print axioms SimApprox.BlockLowerBound
#check SimApprox.BlockLowerBound.mono
#print axioms SimApprox.BlockLowerBound.mono
#check SimApprox.uniform_block_field
#print axioms SimApprox.uniform_block_field
#check SimApprox.uniform_block
#print axioms SimApprox.uniform_block

-- SimApprox/Cut/SmallSide.lean
#check SimApprox.remove_block_bound
#print axioms SimApprox.remove_block_bound
#check SimApprox.small_side_recurrence
#print axioms SimApprox.small_side_recurrence

-- SimApprox/Cut/BlockStep.lean
#check SimApprox.mulVec_sq_le_matrixSqF
#print axioms SimApprox.mulVec_sq_le_matrixSqF
#check SimApprox.exists_small_row_direction
#print axioms SimApprox.exists_small_row_direction

-- SimApprox/Cut/RankDrop.lean
#check SimApprox.unit_dot_star
#print axioms SimApprox.unit_dot_star
#check SimApprox.matrixSqF_outer
#print axioms SimApprox.matrixSqF_outer
#print SimApprox.dropLine
#print axioms SimApprox.dropLine
#check SimApprox.rank_dropLine
#print axioms SimApprox.rank_dropLine
#check SimApprox.matrixSqF_dropLine_error
#print axioms SimApprox.matrixSqF_dropLine_error
#check SimApprox.matrixSqF_dropLine_le
#print axioms SimApprox.matrixSqF_dropLine_le

-- SimApprox/Cut/Compressed.lean
#print SimApprox.CompressedTests
#print axioms SimApprox.CompressedTests
#check SimApprox.CompressedTests.drop
#print axioms SimApprox.CompressedTests.drop
#check SimApprox.compressed_rank_approx
#print axioms SimApprox.compressed_rank_approx
#check SimApprox.compressed_block_approx
#print axioms SimApprox.compressed_block_approx

-- SimApprox/Cut/MoveBlock.lean
#print SimApprox.contractColumn
#print axioms SimApprox.contractColumn
#check SimApprox.rank_contractColumn
#print axioms SimApprox.rank_contractColumn
#check SimApprox.matrixSqF_contractColumn
#print axioms SimApprox.matrixSqF_contractColumn
#print SimApprox.moveBlock
#print axioms SimApprox.moveBlock
#check SimApprox.contract_moveBlock
#print axioms SimApprox.contract_moveBlock
#check SimApprox.approximate_contract
#print axioms SimApprox.approximate_contract
#check SimApprox.compressed_small_sides
#print axioms SimApprox.compressed_small_sides

-- SimApprox/Poly/PseudoDiv.lean
#check SimApprox.pseudo_div_of_lt
#print axioms SimApprox.pseudo_div_of_lt
#check SimApprox.pseudo_div
#print axioms SimApprox.pseudo_div
#check SimApprox.pseudo_div_family
#print axioms SimApprox.pseudo_div_family
#check SimApprox.pseudo_div_eval
#print axioms SimApprox.pseudo_div_eval
#check SimApprox.eval₂_zero_of_coeff
#print axioms SimApprox.eval₂_zero_of_coeff
#check SimApprox.pseudo_div_elim
#print axioms SimApprox.pseudo_div_elim

-- SimApprox/Poly/OneRoot.lean
#check SimApprox.moderate_remainder
#print axioms SimApprox.moderate_remainder
#check SimApprox.near_root
#print axioms SimApprox.near_root

-- SimApprox/Poly/Minimal.lean
#check SimApprox.minimal_polynomial_dichotomy
#print axioms SimApprox.minimal_polynomial_dichotomy

-- SimApprox/Poly/ScaleEval.lean
#check SimApprox.moderate_of_small_sub
#print axioms SimApprox.moderate_of_small_sub
#check SimApprox.moderate_eval₂
#print axioms SimApprox.moderate_eval₂
#check SimApprox.small_eval₂_sub
#print axioms SimApprox.small_eval₂_sub
#check SimApprox.moderate_mv_eval
#print axioms SimApprox.moderate_mv_eval
#check SimApprox.small_mv_eval_sub
#print axioms SimApprox.small_mv_eval_sub
#check SimApprox.eval_fin_cons
#print axioms SimApprox.eval_fin_cons

-- SimApprox/Poly/Lift.lean
#check SimApprox.lift_fixed_system
#print axioms SimApprox.lift_fixed_system
#check SimApprox.lift_finite_system
#print axioms SimApprox.lift_finite_system

-- SimApprox/Poly/Complex.lean
#print SimApprox.complexCoords
#print axioms SimApprox.complexCoords
#print SimApprox.IsComplexPolynomial
#print axioms SimApprox.IsComplexPolynomial
#check SimApprox.IsComplexPolynomial.coord
#print axioms SimApprox.IsComplexPolynomial.coord
#check SimApprox.IsComplexPolynomial.const
#print axioms SimApprox.IsComplexPolynomial.const
#check SimApprox.IsComplexPolynomial.add
#print axioms SimApprox.IsComplexPolynomial.add
#check SimApprox.IsComplexPolynomial.sub
#print axioms SimApprox.IsComplexPolynomial.sub
#check SimApprox.IsComplexPolynomial.mul
#print axioms SimApprox.IsComplexPolynomial.mul
#check SimApprox.IsComplexPolynomial.pow
#print axioms SimApprox.IsComplexPolynomial.pow
#check SimApprox.IsComplexPolynomial.conj
#print axioms SimApprox.IsComplexPolynomial.conj
#check SimApprox.IsComplexPolynomial.re
#print axioms SimApprox.IsComplexPolynomial.re
#check SimApprox.IsComplexPolynomial.im
#print axioms SimApprox.IsComplexPolynomial.im
#check SimApprox.IsComplexPolynomial.sum
#print axioms SimApprox.IsComplexPolynomial.sum
#check SimApprox.IsComplexPolynomial.prod
#print axioms SimApprox.IsComplexPolynomial.prod
#check SimApprox.IsComplexPolynomial.mv_eval
#print axioms SimApprox.IsComplexPolynomial.mv_eval
#check SimApprox.lift_complex_system
#print axioms SimApprox.lift_complex_system
#check SimApprox.lift_complex_system_real
#print axioms SimApprox.lift_complex_system_real

-- SimApprox/Cut/Projection.lean
#check SimApprox.exists_column_projection
#print axioms SimApprox.exists_column_projection

-- SimApprox/Cut/Local.lean
#check SimApprox.mapAxes_one
#print axioms SimApprox.mapAxes_one
#check SimApprox.mapAxes_mul
#print axioms SimApprox.mapAxes_mul
#check SimApprox.blockMap_identity
#print axioms SimApprox.blockMap_identity
#check SimApprox.local_axis_map
#print axioms SimApprox.local_axis_map
#check SimApprox.matrixSqF_eq_zero
#print axioms SimApprox.matrixSqF_eq_zero
#check SimApprox.project_axes_contractive
#print axioms SimApprox.project_axes_contractive
#check SimApprox.project_axes
#print axioms SimApprox.project_axes
#check SimApprox.rank_singleton_blockMap
#print axioms SimApprox.rank_singleton_blockMap
#check SimApprox.project_cutwise
#print axioms SimApprox.project_cutwise

-- SimApprox/Extract/Gap.lean
#check SimApprox.sqF_triangle_sq
#print axioms SimApprox.sqF_triangle_sq
#check SimApprox.select_active_rank
#print axioms SimApprox.select_active_rank
#print SimApprox.GapClaim
#print axioms SimApprox.GapClaim
#check SimApprox.GapClaim.sequential
#print axioms SimApprox.GapClaim.sequential
#check SimApprox.SequentialClaim.gap
#print axioms SimApprox.SequentialClaim.gap
#check SimApprox.simultaneous_iff_gap
#print axioms SimApprox.simultaneous_iff_gap

-- SimApprox/Poly/MatrixSystem.lean
#print SimApprox.IsPolynomialMatrix
#print axioms SimApprox.IsPolynomialMatrix
#check SimApprox.IsPolynomialMatrix.const
#print axioms SimApprox.IsPolynomialMatrix.const
#check SimApprox.IsPolynomialMatrix.add
#print axioms SimApprox.IsPolynomialMatrix.add
#check SimApprox.IsPolynomialMatrix.sub
#print axioms SimApprox.IsPolynomialMatrix.sub
#check SimApprox.IsPolynomialMatrix.smul
#print axioms SimApprox.IsPolynomialMatrix.smul
#check SimApprox.IsPolynomialMatrix.mul
#print axioms SimApprox.IsPolynomialMatrix.mul
#check SimApprox.IsPolynomialMatrix.conjTranspose
#print axioms SimApprox.IsPolynomialMatrix.conjTranspose
#check SimApprox.IsPolynomialMatrix.submatrix
#print axioms SimApprox.IsPolynomialMatrix.submatrix
#check SimApprox.IsPolynomialMatrix.pow
#print axioms SimApprox.IsPolynomialMatrix.pow
#check SimApprox.IsPolynomialMatrix.det
#print axioms SimApprox.IsPolynomialMatrix.det
#check SimApprox.IsPolynomialMatrix.minor
#print axioms SimApprox.IsPolynomialMatrix.minor
#check SimApprox.lift_commuting
#print axioms SimApprox.lift_commuting
#check SimApprox.lift_commuting_real
#print axioms SimApprox.lift_commuting_real

-- SimApprox/Poly/Triangular.lean
#check SimApprox.lift_triangular_system
#print axioms SimApprox.lift_triangular_system
#check SimApprox.diagonal_classes
#print axioms SimApprox.diagonal_classes
#check SimApprox.lift_diagonal_classes
#print axioms SimApprox.lift_diagonal_classes

-- SimApprox/Core/Words.lean
#print SimApprox.Word
#print axioms SimApprox.Word
#print SimApprox.emptyWord
#print axioms SimApprox.emptyWord
#check SimApprox.card_word
#print axioms SimApprox.card_word
#check SimApprox.card_word_le
#print axioms SimApprox.card_word_le
#print SimApprox.wordEval
#print axioms SimApprox.wordEval
#check SimApprox.wordEval_empty
#print axioms SimApprox.wordEval_empty
#check SimApprox.words_span
#print axioms SimApprox.words_span
#check SimApprox.exists_word_expansion
#print axioms SimApprox.exists_word_expansion
#print SimApprox.wordCoeffs
#print axioms SimApprox.wordCoeffs
#check SimApprox.wordCoeffs_spec
#print axioms SimApprox.wordCoeffs_spec

-- SimApprox/Core/Signs.lean
#check SimApprox.bang_signs
#print axioms SimApprox.bang_signs
#check SimApprox.bang_unit
#print axioms SimApprox.bang_unit
#check SimApprox.joint_functional
#print axioms SimApprox.joint_functional

-- SimApprox/Core/Readout.lean
#print SimApprox.matrixSqF
#print axioms SimApprox.matrixSqF
#check SimApprox.matrixSqF_nonneg
#print axioms SimApprox.matrixSqF_nonneg
#check SimApprox.matrixSqF_transpose
#print axioms SimApprox.matrixSqF_transpose
#check SimApprox.matrixSqF_mul_le
#print axioms SimApprox.matrixSqF_mul_le
#check SimApprox.matrixSqF_sub_le
#print axioms SimApprox.matrixSqF_sub_le
#check SimApprox.matrixSqF_reindex
#print axioms SimApprox.matrixSqF_reindex
#print SimApprox.readoutMatrix
#print axioms SimApprox.readoutMatrix
#check SimApprox.readout_apply
#print axioms SimApprox.readout_apply
#check SimApprox.readout_eq_mul
#print axioms SimApprox.readout_eq_mul
#check SimApprox.rank_readout_le
#print axioms SimApprox.rank_readout_le
#check SimApprox.readout_sub
#print axioms SimApprox.readout_sub
#check SimApprox.matrixSqF_readout_le
#print axioms SimApprox.matrixSqF_readout_le
#print SimApprox.withFunctional
#print axioms SimApprox.withFunctional
#check SimApprox.matrixSqF_withFunctional
#print axioms SimApprox.matrixSqF_withFunctional
#print SimApprox.readoutCut
#print axioms SimApprox.readoutCut
#check SimApprox.readoutCut_apply
#print axioms SimApprox.readoutCut_apply
#check SimApprox.rank_readoutCut_le
#print axioms SimApprox.rank_readoutCut_le
#check SimApprox.readoutCut_error
#print axioms SimApprox.readoutCut_error
#check SimApprox.readoutCut_approx
#print axioms SimApprox.readoutCut_approx
#print SimApprox.readoutRows
#print axioms SimApprox.readoutRows
#check SimApprox.readout_column_partition
#print axioms SimApprox.readout_column_partition
#print SimApprox.readoutCols
#print axioms SimApprox.readoutCols
#check SimApprox.readoutRows_split
#print axioms SimApprox.readoutRows_split
#check SimApprox.readoutCols_split
#print axioms SimApprox.readoutCols_split
#print SimApprox.contractMatrices
#print axioms SimApprox.contractMatrices
#print SimApprox.wordReadout
#print axioms SimApprox.wordReadout
#check SimApprox.wordReadout_entry
#print axioms SimApprox.wordReadout_entry
#check SimApprox.coreMatrix_absorb
#print axioms SimApprox.coreMatrix_absorb
#check SimApprox.core_readout_approx
#print axioms SimApprox.core_readout_approx
#check SimApprox.readout_small
#print axioms SimApprox.readout_small

-- SimApprox/Core/ExactRank.lean
#check SimApprox.matrix_inv_mem
#print axioms SimApprox.matrix_inv_mem
#print SimApprox.wordMap
#print axioms SimApprox.wordMap
#check SimApprox.wordMap_mul_apply
#print axioms SimApprox.wordMap_mul_apply
#check SimApprox.comm_adjoin
#print axioms SimApprox.comm_adjoin
#print SimApprox.siteProduct
#print axioms SimApprox.siteProduct
#print SimApprox.cutProduct
#print axioms SimApprox.cutProduct
#check SimApprox.siteProduct_empty
#print axioms SimApprox.siteProduct_empty
#check SimApprox.siteProduct_split
#print axioms SimApprox.siteProduct_split
#print SimApprox.coreCoord
#print axioms SimApprox.coreCoord
#check SimApprox.coreCoord_split
#print axioms SimApprox.coreCoord_split
#print SimApprox.coreRow
#print axioms SimApprox.coreRow
#print SimApprox.coreCol
#print axioms SimApprox.coreCol
#print SimApprox.coreMatrix
#print axioms SimApprox.coreMatrix
#check SimApprox.coreMatrix_apply_split
#print axioms SimApprox.coreMatrix_apply_split
#print SimApprox.exactTensor
#print axioms SimApprox.exactTensor
#check SimApprox.flat_exactTensor
#print axioms SimApprox.flat_exactTensor
#check SimApprox.exact_rank
#print axioms SimApprox.exact_rank

-- SimApprox/Poly/Stability.lean
#check SimApprox.moderate_complexCoords
#print axioms SimApprox.moderate_complexCoords
#check SimApprox.small_complexCoords_sub
#print axioms SimApprox.small_complexCoords_sub
#check SimApprox.IsComplexPolynomial.moderate
#print axioms SimApprox.IsComplexPolynomial.moderate
#check SimApprox.IsComplexPolynomial.small_sub
#print axioms SimApprox.IsComplexPolynomial.small_sub

-- SimApprox/Core/Minors.lean
#check SimApprox.select_rows
#print axioms SimApprox.select_rows
#check SimApprox.exists_nonsingular_minor
#print axioms SimApprox.exists_nonsingular_minor
#check SimApprox.rank_le_iff_minors
#print axioms SimApprox.rank_le_iff_minors

-- SimApprox/Core/Repair.lean
#check SimApprox.small_minor_of_approx
#print axioms SimApprox.small_minor_of_approx
#check SimApprox.repair_rank_system
#print axioms SimApprox.repair_rank_system

-- SimApprox/Core/Kernel.lean
#print SimApprox.wordKernel
#print axioms SimApprox.wordKernel
#check SimApprox.coreMatrix_eq_wordKernel
#print axioms SimApprox.coreMatrix_eq_wordKernel
#check SimApprox.polynomial_wordEval
#print axioms SimApprox.polynomial_wordEval
#check SimApprox.polynomial_wordKernel
#print axioms SimApprox.polynomial_wordKernel
#check SimApprox.repair_word_kernels
#print axioms SimApprox.repair_word_kernels

-- SimApprox/Core/Real.lean
#check SimApprox.rank_field_map
#print axioms SimApprox.rank_field_map
#check SimApprox.wordEval_field_map
#print axioms SimApprox.wordEval_field_map
#check SimApprox.wordKernel_field_map
#print axioms SimApprox.wordKernel_field_map
#check SimApprox.ofReal_matrix_re
#print axioms SimApprox.ofReal_matrix_re
#check SimApprox.real_wordKernel_rank
#print axioms SimApprox.real_wordKernel_rank
#check SimApprox.real_commute
#print axioms SimApprox.real_commute

-- SimApprox/Scale/Reduction.lean
#print SimApprox.UnitArray
#print axioms SimApprox.UnitArray
#print SimApprox.Threshold
#print axioms SimApprox.Threshold
#print SimApprox.SequentialClaim
#print axioms SimApprox.SequentialClaim
#check SimApprox.Threshold.mono
#print axioms SimApprox.Threshold.mono
#check SimApprox.Threshold.fieldClaim
#print axioms SimApprox.Threshold.fieldClaim
#check SimApprox.FieldClaim.sequential
#print axioms SimApprox.FieldClaim.sequential
#check SimApprox.SequentialClaim.threshold
#print axioms SimApprox.SequentialClaim.threshold
#check SimApprox.simultaneous_iff_sequential
#print axioms SimApprox.simultaneous_iff_sequential

-- SimApprox/RankOne.lean
#check SimApprox.rank_blockMap_one
#print axioms SimApprox.rank_blockMap_one
#check SimApprox.simultaneous_rank_one
#print axioms SimApprox.simultaneous_rank_one
#check SimApprox.rank_one_field
#print axioms SimApprox.rank_one_field
#check SimApprox.rank_one_real_complex
#print axioms SimApprox.rank_one_real_complex

-- Supplement, Proposition S4.1
#print SimApprox.supportArray
#print axioms SimApprox.supportArray
#check SimApprox.rank_supportArray_le
#print axioms SimApprox.rank_supportArray_le
#check SimApprox.rank_supportArray_ge
#print axioms SimApprox.rank_supportArray_ge
#check SimApprox.unseparated_bell_pairs
#print axioms SimApprox.unseparated_bell_pairs
#check SimApprox.fixed_tests_lower
#print axioms SimApprox.fixed_tests_lower

-- Small cuts, Proposition 2.2 and the interpolation for Corollary 8.1
#check SimApprox.small_side_partition
#print axioms SimApprox.small_side_partition
#print SimApprox.CutBudget
#print axioms SimApprox.CutBudget
#print SimApprox.BlockEstimate
#print axioms SimApprox.BlockEstimate
#check SimApprox.CutBudget.mono
#print axioms SimApprox.CutBudget.mono
#check SimApprox.iterate_block_estimate
#print axioms SimApprox.iterate_block_estimate
#check SimApprox.FieldClaim.local_of_cutwise
#print axioms SimApprox.FieldClaim.local_of_cutwise
#check SimApprox.local_of_block_estimate
#print axioms SimApprox.local_of_block_estimate

-- SimApprox/Cut/Regroup.lean
#print SimApprox.rowCut
#print axioms SimApprox.rowCut
#check SimApprox.regroup_cuts
#print axioms SimApprox.regroup_cuts

-- SimApprox/Cut/Isometry.lean
#check SimApprox.exists_column_frame
#print axioms SimApprox.exists_column_frame
#check SimApprox.matrixSqF_frame
#print axioms SimApprox.matrixSqF_frame
#check SimApprox.matrixSqF_adjoint_frame
#print axioms SimApprox.matrixSqF_adjoint_frame
#check SimApprox.matrixSqF_projection_step
#print axioms SimApprox.matrixSqF_projection_step

-- SimApprox/Cut/RowMap.lean
#print SimApprox.rowMap
#print axioms SimApprox.rowMap
#check SimApprox.rowMap_one
#print axioms SimApprox.rowMap_one
#check SimApprox.rowMap_mul
#print axioms SimApprox.rowMap_mul
#check SimApprox.rowMap_adjoint
#print axioms SimApprox.rowMap_adjoint
#check SimApprox.rowMap_frame
#print axioms SimApprox.rowMap_frame
#check SimApprox.rowMap_col
#print axioms SimApprox.rowMap_col
#check SimApprox.rank_moveBlock_rowMap
#print axioms SimApprox.rank_moveBlock_rowMap
#print SimApprox.singletonCoord
#print axioms SimApprox.singletonCoord
#print SimApprox.onlyAxis
#print axioms SimApprox.onlyAxis
#check SimApprox.rowMap_onlyAxis_col
#print axioms SimApprox.rowMap_onlyAxis_col

-- SimApprox/Cut/RowProjection.lean
#check SimApprox.row_frame_of_witness
#print axioms SimApprox.row_frame_of_witness
#check SimApprox.compress_rows
#print axioms SimApprox.compress_rows

-- SimApprox/Cut/SmallCuts.lean
#check SimApprox.matrixSqF_moveBlock
#print axioms SimApprox.matrixSqF_moveBlock
#check SimApprox.grouped_small_sides
#print axioms SimApprox.grouped_small_sides
#check SimApprox.block_estimate_of_lower
#print axioms SimApprox.block_estimate_of_lower
#check SimApprox.uniform_block_estimate
#print axioms SimApprox.uniform_block_estimate
#check SimApprox.small_sides_field
#print axioms SimApprox.small_sides_field
#check SimApprox.small_sides
#print axioms SimApprox.small_sides

-- SimApprox/Extract/Pad.lean
#check SimApprox.padding_frame
#print axioms SimApprox.padding_frame

-- SimApprox/Extract/Bounded.lean
#check SimApprox.sqF_mapAxes_frame
#print axioms SimApprox.sqF_mapAxes_frame
#check SimApprox.sqF_mapAxes_adjoint
#print axioms SimApprox.sqF_mapAxes_adjoint
#check SimApprox.mapAxes_frame_left
#print axioms SimApprox.mapAxes_frame_left
#check SimApprox.cutwise_frame_iff
#print axioms SimApprox.cutwise_frame_iff
#check SimApprox.singleton_frame
#print axioms SimApprox.singleton_frame
#check SimApprox.sqF_frame
#print axioms SimApprox.sqF_frame
#check SimApprox.bounded_coordinates
#print axioms SimApprox.bounded_coordinates

-- SimApprox/Extract/SmallAnchor.lean
#check SimApprox.small_anchor_cut
#print axioms SimApprox.small_anchor_cut
#check SimApprox.anchor_gap_of_budget
#print axioms SimApprox.anchor_gap_of_budget
#check SimApprox.cutwise_near
#print axioms SimApprox.cutwise_near
#check SimApprox.small_anchor
#print axioms SimApprox.small_anchor

-- SimApprox/Extract/Factor.lean
#check SimApprox.exists_gap_factor
#print axioms SimApprox.exists_gap_factor

-- SimApprox/Extract/Reference.lean
#print SimApprox.ReferenceCut
#print axioms SimApprox.ReferenceCut
#check SimApprox.reference_of_anchor
#print axioms SimApprox.reference_of_anchor
#check SimApprox.reference_cut
#print axioms SimApprox.reference_cut
#print SimApprox.ReferenceClaim
#print axioms SimApprox.ReferenceClaim
#check SimApprox.ReferenceClaim.gap
#print axioms SimApprox.ReferenceClaim.gap
#check SimApprox.simultaneous_of_reference
#print axioms SimApprox.simultaneous_of_reference

-- SimApprox/Extract/GoodBlocks.lean
#print SimApprox.GoodBlock
#print axioms SimApprox.GoodBlock
#check SimApprox.BlockLowerBound.good_blocks
#print axioms SimApprox.BlockLowerBound.good_blocks
#check SimApprox.good_blocks_field
#print axioms SimApprox.good_blocks_field
#check SimApprox.good_blocks
#print axioms SimApprox.good_blocks
#check SimApprox.uniform_pair_blocks
#print axioms SimApprox.uniform_pair_blocks

-- SimApprox/Extract/SliceFit.lean
#check SimApprox.perturbed_slice_lower
#print axioms SimApprox.perturbed_slice_lower
#check SimApprox.exists_slice_fit
#print axioms SimApprox.exists_slice_fit

-- SimApprox/Extract/Commute.lean
#check SimApprox.matrixSqF_cancel_approx_right
#print axioms SimApprox.matrixSqF_cancel_approx_right
#check SimApprox.matrixSqF_slice_commutator
#print axioms SimApprox.matrixSqF_slice_commutator

-- SimApprox/Extract/ReadSlices.lean
#check SimApprox.exists_common_slice_space
#print axioms SimApprox.exists_common_slice_space
#check SimApprox.exists_slice_family_fit
#print axioms SimApprox.exists_slice_family_fit

-- SimApprox/Distance.lean
#print SimApprox.rankSet
#print axioms SimApprox.rankSet
#check SimApprox.rankSet_closed
#print axioms SimApprox.rankSet_closed
#check SimApprox.rankSet_zero
#print axioms SimApprox.rankSet_zero
#print SimApprox.rankDistance
#print axioms SimApprox.rankDistance
#print SimApprox.cutError
#print axioms SimApprox.cutError
#print SimApprox.jointError
#print axioms SimApprox.jointError
#print SimApprox.maxError
#print axioms SimApprox.maxError
#check SimApprox.dist_array_sq
#print axioms SimApprox.dist_array_sq
#check SimApprox.rankDistance_attained
#print axioms SimApprox.rankDistance_attained
#check SimApprox.rankDistance_sq_le
#print axioms SimApprox.rankDistance_sq_le
#check SimApprox.rankDistance_lipschitz
#print axioms SimApprox.rankDistance_lipschitz
#check SimApprox.cutError_nonneg
#print axioms SimApprox.cutError_nonneg
#check SimApprox.jointError_nonneg
#print axioms SimApprox.jointError_nonneg
#check SimApprox.cutError_le_maxError
#print axioms SimApprox.cutError_le_maxError
#check SimApprox.maxError_nonneg
#print axioms SimApprox.maxError_nonneg
#check SimApprox.maxError_eq_cutError
#print axioms SimApprox.maxError_eq_cutError
#check SimApprox.maxError_lipschitz
#print axioms SimApprox.maxError_lipschitz
#check SimApprox.jointError_attained
#print axioms SimApprox.jointError_attained
#check SimApprox.jointError_sq_le
#print axioms SimApprox.jointError_sq_le
#check SimApprox.cutBudget_iff
#print axioms SimApprox.cutBudget_iff
#check SimApprox.cutwise_iff_maxError
#print axioms SimApprox.cutwise_iff_maxError
#check SimApprox.maxError_le_jointError
#print axioms SimApprox.maxError_le_jointError
#check SimApprox.cutError_minimum
#print axioms SimApprox.cutError_minimum
#check SimApprox.jointError_le_norm
#print axioms SimApprox.jointError_le_norm
#check SimApprox.small_sides_distance
#print axioms SimApprox.small_sides_distance

-- SimApprox/MetricClaim.lean
#print SimApprox.MetricClaim
#print axioms SimApprox.MetricClaim
#check SimApprox.fieldClaim_iff_error
#print axioms SimApprox.fieldClaim_iff_error
#check SimApprox.metricClaim_iff_fieldClaim
#print axioms SimApprox.metricClaim_iff_fieldClaim
#check SimApprox.simultaneous_iff_metric
#print axioms SimApprox.simultaneous_iff_metric
#check SimApprox.sqF_smul
#print axioms SimApprox.sqF_smul
#check SimApprox.rankDistance_smul_le
#print axioms SimApprox.rankDistance_smul_le
#check SimApprox.rankDistance_smul
#print axioms SimApprox.rankDistance_smul
#check SimApprox.maxError_smul
#print axioms SimApprox.maxError_smul
#check SimApprox.MetricClaim.homogeneous
#print axioms SimApprox.MetricClaim.homogeneous
#check SimApprox.MetricClaim.interpolate
#print axioms SimApprox.MetricClaim.interpolate

-- SimApprox/Singular/Basis.lean
#print SimApprox.singularSq
#print axioms SimApprox.singularSq
#check SimApprox.singularSq_antitone
#print axioms SimApprox.singularSq_antitone
#check SimApprox.singularSq_nonneg
#print axioms SimApprox.singularSq_nonneg
#print SimApprox.singularValue
#print axioms SimApprox.singularValue
#check SimApprox.singularValue_sq
#print axioms SimApprox.singularValue_sq
#check SimApprox.singularValue_antitone
#print axioms SimApprox.singularValue_antitone
#check SimApprox.singular_basis
#print axioms SimApprox.singular_basis
#check SimApprox.diagonal_tail_witness
#print axioms SimApprox.diagonal_tail_witness

-- SimApprox/Singular/Tail.lean
#check SimApprox.weighted_sum_le_head
#print axioms SimApprox.weighted_sum_le_head
#check SimApprox.tail_le_weighted_sum
#print axioms SimApprox.tail_le_weighted_sum
#check SimApprox.matrixSqF_projected_diagonal
#print axioms SimApprox.matrixSqF_projected_diagonal
#check SimApprox.diagonal_tail_le
#print axioms SimApprox.diagonal_tail_le

-- SimApprox/Singular/Best.lean
#check SimApprox.best_approximation
#print axioms SimApprox.best_approximation
#check SimApprox.cutError_singular_tail
#print axioms SimApprox.cutError_singular_tail

-- SimApprox/Obstruction.lean
#print SimApprox.bellPairs
#print axioms SimApprox.bellPairs
#check SimApprox.bellPairs_prefix_ranks
#print axioms SimApprox.bellPairs_prefix_ranks
#check SimApprox.bellPairs_cross
#print axioms SimApprox.bellPairs_cross
#check SimApprox.bellPairs_sqF
#print axioms SimApprox.bellPairs_sqF
#check SimApprox.bellPairs_lower
#print axioms SimApprox.bellPairs_lower
#check SimApprox.bellPairs_jointError
#print axioms SimApprox.bellPairs_jointError

-- SimApprox/Supplement/Counterexample.lean
#print SimApprox.SeparatesDisjointPairs
#print axioms SimApprox.SeparatesDisjointPairs
#print SimApprox.SeparatesLargeAxes
#print axioms SimApprox.SeparatesLargeAxes
#print SimApprox.FourAxis.tests
#print axioms SimApprox.FourAxis.tests
#check SimApprox.FourAxis.separates_pairs
#print axioms SimApprox.FourAxis.separates_pairs
#check SimApprox.FourAxis.separates_axes
#print axioms SimApprox.FourAxis.separates_axes
#print SimApprox.FourAxis.baseDims
#print axioms SimApprox.FourAxis.baseDims
#print SimApprox.FourAxis.baseWord
#print axioms SimApprox.FourAxis.baseWord
#check SimApprox.FourAxis.base_lt
#print axioms SimApprox.FourAxis.base_lt
#print SimApprox.FourAxis.dims
#print axioms SimApprox.FourAxis.dims
#print SimApprox.FourAxis.word
#print axioms SimApprox.FourAxis.word
#print SimApprox.FourAxis.tensor
#print axioms SimApprox.FourAxis.tensor
#check SimApprox.FourAxis.ranks
#print axioms SimApprox.FourAxis.ranks
#check SimApprox.FourAxis.tensor_eq_products
#print axioms SimApprox.FourAxis.tensor_eq_products
#check SimApprox.FourAxis.rank_increment
#print axioms SimApprox.FourAxis.rank_increment
#check SimApprox.rank_two_counterexample
#print axioms SimApprox.rank_two_counterexample

-- SimApprox/Supplement/List.lean
#print SimApprox.testCount
#print axioms SimApprox.testCount
#print SimApprox.testCondition
#print axioms SimApprox.testCondition
#print SimApprox.testTheta
#print axioms SimApprox.testTheta
#print SimApprox.testLength
#print axioms SimApprox.testLength
#check SimApprox.testTheta_bounds
#print axioms SimApprox.testTheta_bounds
#check SimApprox.test_list
#print axioms SimApprox.test_list
#check SimApprox.testLength_log
#print axioms SimApprox.testLength_log

-- SimApprox/Supplement/Entropy.lean
#check SimApprox.entropy_cover
#print axioms SimApprox.entropy_cover
#print SimApprox.finiteEntropy
#print axioms SimApprox.finiteEntropy
#check SimApprox.finiteEntropy_nonneg
#print axioms SimApprox.finiteEntropy_nonneg
#check SimApprox.finiteEntropy_lower
#print axioms SimApprox.finiteEntropy_lower
#check SimApprox.binaryEntropy_sq_le
#print axioms SimApprox.binaryEntropy_sq_le
#check SimApprox.finiteEntropy_upper
#print axioms SimApprox.finiteEntropy_upper
#check SimApprox.testCondition.entropy_cover
#print axioms SimApprox.testCondition.entropy_cover
#print SimApprox.testGamma
#print axioms SimApprox.testGamma
#check SimApprox.testGamma_pos
#print axioms SimApprox.testGamma_pos
#check SimApprox.finiteEntropy_of_atom
#print axioms SimApprox.finiteEntropy_of_atom
#check SimApprox.testCondition.entropy_test
#print axioms SimApprox.testCondition.entropy_test
#print SimApprox.testDimension
#print axioms SimApprox.testDimension
#print SimApprox.testCoefficient
#print axioms SimApprox.testCoefficient
#check SimApprox.testDimension_ge
#print axioms SimApprox.testDimension_ge
#check SimApprox.testDimension_poly
#print axioms SimApprox.testDimension_poly
#check SimApprox.testCoefficient_nonneg
#print axioms SimApprox.testCoefficient_nonneg
#check SimApprox.testCoefficient_poly
#print axioms SimApprox.testCoefficient_poly
#print SimApprox.spectralEntropy
#print axioms SimApprox.spectralEntropy
#check SimApprox.testCondition.smallSide_le
#print axioms SimApprox.testCondition.smallSide_le
#check SimApprox.testCoefficient_zeroTail
#print axioms SimApprox.testCoefficient_zeroTail
#check SimApprox.testCoefficient_sq
#print axioms SimApprox.testCoefficient_sq

-- SimApprox/Supplement/Intersection.lean
#print SimApprox.testMeet
#print axioms SimApprox.testMeet
#check SimApprox.testMeet_empty
#print axioms SimApprox.testMeet_empty
#check SimApprox.testMeet_insert
#print axioms SimApprox.testMeet_insert
#check SimApprox.testCondition.testMeet_singleton
#print axioms SimApprox.testCondition.testMeet_singleton
#print SimApprox.IntersectionBound
#print axioms SimApprox.IntersectionBound
#check SimApprox.cutError_antitone
#print axioms SimApprox.cutError_antitone
#check SimApprox.cutError_univ
#print axioms SimApprox.cutError_univ
#check SimApprox.cutError_empty
#print axioms SimApprox.cutError_empty
#check SimApprox.IntersectionBound.iterate
#print axioms SimApprox.IntersectionBound.iterate
#check SimApprox.testCondition.singleton_error
#print axioms SimApprox.testCondition.singleton_error
#check SimApprox.cutError_mapAxes_le
#print axioms SimApprox.cutError_mapAxes_le
#check SimApprox.testCondition.project
#print axioms SimApprox.testCondition.project
#check SimApprox.cutError_mapAxes_frame
#print axioms SimApprox.cutError_mapAxes_frame
#check SimApprox.bounded_cutErrors
#print axioms SimApprox.bounded_cutErrors
#check SimApprox.testCondition.compress
#print axioms SimApprox.testCondition.compress

-- SimApprox/MetricClaim.lean
#check SimApprox.metric_bound_iff
#print axioms SimApprox.metric_bound_iff

-- SimApprox/LocalTests.lean
#print SimApprox.LocalClaim
#print axioms SimApprox.LocalClaim
#check SimApprox.LocalClaim.metric
#print axioms SimApprox.LocalClaim.metric
#check SimApprox.FieldClaim.local_bound
#print axioms SimApprox.FieldClaim.local_bound
#check SimApprox.simultaneous_iff_local
#print axioms SimApprox.simultaneous_iff_local

-- SimApprox/Singular/Cap.lean
#check SimApprox.diagonal_row_energy
#print axioms SimApprox.diagonal_row_energy
#check SimApprox.diagonal_adjoint_energy
#print axioms SimApprox.diagonal_adjoint_energy
#check SimApprox.singularValue_nonneg
#print axioms SimApprox.singularValue_nonneg
#check SimApprox.cap_rows
#print axioms SimApprox.cap_rows
#check SimApprox.matrix_cap
#print axioms SimApprox.matrix_cap
#check SimApprox.matrixSqF_mul_contractive
#print axioms SimApprox.matrixSqF_mul_contractive

-- SimApprox/Supplement/Cross.lean
#print SimApprox.crossA
#print axioms SimApprox.crossA
#print SimApprox.crossB
#print axioms SimApprox.crossB

-- SimApprox/Supplement/FourBlocks.lean
#check SimApprox.four_blocks_eq
#print axioms SimApprox.four_blocks_eq
#check SimApprox.four_blocks
#print axioms SimApprox.four_blocks

-- SimApprox/Supplement/Tests.lean
#print SimApprox.testError
#print axioms SimApprox.testError
#check SimApprox.testError_nonneg
#print axioms SimApprox.testError_nonneg
#check SimApprox.cutError_le_testError
#print axioms SimApprox.cutError_le_testError
#check SimApprox.testError_le_iff
#print axioms SimApprox.testError_le_iff
#print SimApprox.CappedSpectra
#print axioms SimApprox.CappedSpectra
#print SimApprox.TestInputs
#print axioms SimApprox.TestInputs
#check SimApprox.TestInputs.smallSide
#print axioms SimApprox.TestInputs.smallSide
#print SimApprox.TestMax
#print axioms SimApprox.TestMax
#check SimApprox.test_max_error
#print axioms SimApprox.test_max_error
#print SimApprox.testInterpolation
#print axioms SimApprox.testInterpolation
#print SimApprox.testExponent
#print axioms SimApprox.testExponent
#check SimApprox.testExponent_pos
#print axioms SimApprox.testExponent_pos
#check SimApprox.MetricClaim.of_tests
#print axioms SimApprox.MetricClaim.of_tests
#check SimApprox.testCondition.testError_attained
#print axioms SimApprox.testCondition.testError_attained
#print SimApprox.TestJoint
#print axioms SimApprox.TestJoint
#check SimApprox.TestMax.joint
#print axioms SimApprox.TestMax.joint
#check SimApprox.test_simultaneous
#print axioms SimApprox.test_simultaneous

-- SimApprox/Algebra/Primary.lean
#check SimApprox.primary_polynomial
#print axioms SimApprox.primary_polynomial
#check SimApprox.strict_list_prod_zero
#print axioms SimApprox.strict_list_prod_zero
#check SimApprox.triangular_aeval
#print axioms SimApprox.triangular_aeval
#check SimApprox.commute_aeval_left
#print axioms SimApprox.commute_aeval_left
#check SimApprox.primary_mixed_zero
#print axioms SimApprox.primary_mixed_zero
#check SimApprox.primary_components
#print axioms SimApprox.primary_components

-- SimApprox/Hilbert.lean
#print SimApprox.HasSchmidtExpansion
#print axioms SimApprox.HasSchmidtExpansion
#check SimApprox.schmidt_rank_min
#print axioms SimApprox.schmidt_rank_min
#check SimApprox.hasSchmidtExpansion_iff
#print axioms SimApprox.hasSchmidtExpansion_iff
#print SimApprox.axisCoordinates
#print axioms SimApprox.axisCoordinates
#print SimApprox.basisChange
#print axioms SimApprox.basisChange
#check SimApprox.basisChange_frame
#print axioms SimApprox.basisChange_frame
#check SimApprox.rank_flat_mapAxes_frame
#print axioms SimApprox.rank_flat_mapAxes_frame
#print SimApprox.tensorCoordinates
#print axioms SimApprox.tensorCoordinates
#check SimApprox.tensorCoordinates_tprod
#print axioms SimApprox.tensorCoordinates_tprod
#check SimApprox.tensorCoordinates_inner_tprod
#print axioms SimApprox.tensorCoordinates_inner_tprod
#check SimApprox.tensorCoordinates_sqF
#print axioms SimApprox.tensorCoordinates_sqF
#check SimApprox.tensorCoordinates_change
#print axioms SimApprox.tensorCoordinates_change
#check SimApprox.tensorCoordinates_invariant
#print axioms SimApprox.tensorCoordinates_invariant
#print SimApprox.blockCoordinates
#print axioms SimApprox.blockCoordinates
#print SimApprox.emptyBlockCoordinates
#print axioms SimApprox.emptyBlockCoordinates
#check SimApprox.tensor_schmidt_iff
#print axioms SimApprox.tensor_schmidt_iff

-- SimApprox/Supplement/CrossMap.lean
#check SimApprox.rank_crossA_mul
#print axioms SimApprox.rank_crossA_mul
#check SimApprox.rank_crossB_mul
#print axioms SimApprox.rank_crossB_mul
#check SimApprox.matrixSqF_crossA
#print axioms SimApprox.matrixSqF_crossA
#check SimApprox.matrixSqF_crossB
#print axioms SimApprox.matrixSqF_crossB

-- SimApprox/Supplement/CrossBound.lean
#check SimApprox.cross_bound_sqrt
#print axioms SimApprox.cross_bound_sqrt
#check SimApprox.cross_bound
#print axioms SimApprox.cross_bound

-- SimApprox/Supplement/CapIntersection.lean
#check SimApprox.crossA_budget
#print axioms SimApprox.crossA_budget
#check SimApprox.crossB_budget
#print axioms SimApprox.crossB_budget
#check SimApprox.reindexed_cut_budget
#print axioms SimApprox.reindexed_cut_budget
#check SimApprox.intersection_linear
#print axioms SimApprox.intersection_linear
#check SimApprox.cap_intersection
#print axioms SimApprox.cap_intersection

-- SimApprox/Algebra/Separate.lean
#check SimApprox.exists_max_separating_index
#print axioms SimApprox.exists_max_separating_index
#print SimApprox.primaryFactor
#print axioms SimApprox.primaryFactor
#print SimApprox.primarySeparator
#print axioms SimApprox.primarySeparator
#check SimApprox.primarySeparator_mem
#print axioms SimApprox.primarySeparator_mem
#check SimApprox.primary_aeval_mem
#print axioms SimApprox.primary_aeval_mem
#check SimApprox.primarySeparator_spec
#print axioms SimApprox.primarySeparator_spec
#print SimApprox.IsPrimarySystem
#print axioms SimApprox.IsPrimarySystem
#check SimApprox.separated_primary_components
#print axioms SimApprox.separated_primary_components
#check SimApprox.exists_primary_components
#print axioms SimApprox.exists_primary_components

-- SimApprox/Supplement/BlockAction.lean
#check SimApprox.rank_flat_of_blockMap_le
#print axioms SimApprox.rank_flat_of_blockMap_le
#check SimApprox.cutError_of_blockMap_le
#print axioms SimApprox.cutError_of_blockMap_le

-- SimApprox/Supplement/Spectra.lean
#print SimApprox.cutSpectrum
#print axioms SimApprox.cutSpectrum
#check SimApprox.cutSpectrum_nonneg
#print axioms SimApprox.cutSpectrum_nonneg
#check SimApprox.cutSpectrum_antitone
#print axioms SimApprox.cutSpectrum_antitone
#check SimApprox.card_uniform_coord_le
#print axioms SimApprox.card_uniform_coord_le
#check SimApprox.cutSpectrum_tail
#print axioms SimApprox.cutSpectrum_tail
#check SimApprox.cutSpectrum_mass
#print axioms SimApprox.cutSpectrum_mass
#check SimApprox.cutSpectrum_sq
#print axioms SimApprox.cutSpectrum_sq
#check SimApprox.cutSpectrum_empty
#print axioms SimApprox.cutSpectrum_empty
#check SimApprox.cutError_compl
#print axioms SimApprox.cutError_compl
#check SimApprox.cutSpectrum_compl
#print axioms SimApprox.cutSpectrum_compl
#check SimApprox.cutError_diagonal_rows
#print axioms SimApprox.cutError_diagonal_rows
#check SimApprox.cutSpectrum_diagonal
#print axioms SimApprox.cutSpectrum_diagonal
#check SimApprox.cutSpectrum_tail_set
#print axioms SimApprox.cutSpectrum_tail_set
#check SimApprox.cutSpectrum_capped
#print axioms SimApprox.cutSpectrum_capped

-- SimApprox/Supplement/CapTensor.lean
#check SimApprox.cap_tensor
#print axioms SimApprox.cap_tensor

-- SimApprox/Supplement/Reduction.lean
#print SimApprox.StrongSubadditivity
#print axioms SimApprox.StrongSubadditivity
#check SimApprox.StrongSubadditivity.testInputs
#print axioms SimApprox.StrongSubadditivity.testInputs
#check SimApprox.tests_of_entropy
#print axioms SimApprox.tests_of_entropy
#check SimApprox.joint_tests_of_entropy
#print axioms SimApprox.joint_tests_of_entropy

-- SimApprox/Algebra/Triangularize.lean
#check SimApprox.exists_common_eigenvector
#print axioms SimApprox.exists_common_eigenvector
#check SimApprox.simultaneous_triangularization
#print axioms SimApprox.simultaneous_triangularization

-- SimApprox/Algebra/Merge.lean
#check SimApprox.unitary_entry_le
#print axioms SimApprox.unitary_entry_le
#check SimApprox.moderate_near
#print axioms SimApprox.moderate_near
#check SimApprox.small_near_trans
#print axioms SimApprox.small_near_trans
#check SimApprox.merge_characters
#print axioms SimApprox.merge_characters

-- SimApprox/Algebra/Conjugate.lean
#check SimApprox.distinct_primary_mul_zero
#print axioms SimApprox.distinct_primary_mul_zero
#check SimApprox.primary_power_zero
#print axioms SimApprox.primary_power_zero
#check SimApprox.primary_conjugation
#print axioms SimApprox.primary_conjugation
#check SimApprox.fixed_primary_conjugation
#print axioms SimApprox.fixed_primary_conjugation

-- SimApprox/Algebra/Moderate.lean
#check SimApprox.IsPolynomialMatrix.list_prod
#print axioms SimApprox.IsPolynomialMatrix.list_prod
#check SimApprox.IsPolynomialMatrix.aeval_real
#print axioms SimApprox.IsPolynomialMatrix.aeval_real
#check SimApprox.moderate_matrix_list_prod
#print axioms SimApprox.moderate_matrix_list_prod
#check SimApprox.moderate_matrix_aeval
#print axioms SimApprox.moderate_matrix_aeval
#check SimApprox.moderate_primaryFactor
#print axioms SimApprox.moderate_primaryFactor
#check SimApprox.moderate_primarySeparator
#print axioms SimApprox.moderate_primarySeparator
#check SimApprox.moderate_primary_aeval
#print axioms SimApprox.moderate_primary_aeval
#check SimApprox.exists_apart_separating_index
#print axioms SimApprox.exists_apart_separating_index
#check SimApprox.moderate_primary_components
#print axioms SimApprox.moderate_primary_components

-- SimApprox/Algebra/Grouping.lean
#check SimApprox.moderate_mat_mul
#print axioms SimApprox.moderate_mat_mul
#check SimApprox.moderate_unitary
#print axioms SimApprox.moderate_unitary
#check SimApprox.commute_in_unitary_basis
#print axioms SimApprox.commute_in_unitary_basis
#print SimApprox.PrimaryIndex
#print axioms SimApprox.PrimaryIndex
#print SimApprox.primaryGroup
#print axioms SimApprox.primaryGroup
#check SimApprox.primaryGroup_surjective
#print axioms SimApprox.primaryGroup_surjective
#check SimApprox.grouped_primary
#print axioms SimApprox.grouped_primary

-- SimApprox/Algebra/Transport.lean
#print SimApprox.PrimaryDecomposition
#print axioms SimApprox.PrimaryDecomposition
#check SimApprox.IsPrimarySystem.decomposition
#print axioms SimApprox.IsPrimarySystem.decomposition
#check SimApprox.PrimaryDecomposition.map
#print axioms SimApprox.PrimaryDecomposition.map
#check SimApprox.transport_primary
#print axioms SimApprox.transport_primary

-- SimApprox/Algebra/Decomposition.lean
#check SimApprox.primary_real_subseq
#print axioms SimApprox.primary_real_subseq
#check SimApprox.primaryIndex_card
#print axioms SimApprox.primaryIndex_card
#check SimApprox.repair_primary
#print axioms SimApprox.repair_primary

-- SimApprox/Algebra/Normalize.lean
#print SimApprox.primaryScale
#print axioms SimApprox.primaryScale
#print SimApprox.primaryWeight
#print axioms SimApprox.primaryWeight
#check SimApprox.primaryScale_sq
#print axioms SimApprox.primaryScale_sq
#check SimApprox.primaryScale_ge_one
#print axioms SimApprox.primaryScale_ge_one
#check SimApprox.primaryWeight_unit
#print axioms SimApprox.primaryWeight_unit
#print SimApprox.primaryCombination
#print axioms SimApprox.primaryCombination
#print SimApprox.primaryD
#print axioms SimApprox.primaryD
#print SimApprox.primaryInvD
#print axioms SimApprox.primaryInvD
#print SimApprox.primaryB
#print axioms SimApprox.primaryB
#print SimApprox.primaryN
#print axioms SimApprox.primaryN
#check SimApprox.primaryCombination_mul_proj
#print axioms SimApprox.primaryCombination_mul_proj
#check SimApprox.proj_mul_primaryCombination
#print axioms SimApprox.proj_mul_primaryCombination
#check SimApprox.primaryCombination_mul
#print axioms SimApprox.primaryCombination_mul
#check SimApprox.primaryD_mul_inv
#print axioms SimApprox.primaryD_mul_inv
#check SimApprox.primaryInvD_mul
#print axioms SimApprox.primaryInvD_mul
#check SimApprox.primaryB_mul_proj
#print axioms SimApprox.primaryB_mul_proj
#check SimApprox.primaryCombination_mem
#print axioms SimApprox.primaryCombination_mem
#check SimApprox.primaryD_mem
#print axioms SimApprox.primaryD_mem
#check SimApprox.primaryInvD_mem
#print axioms SimApprox.primaryInvD_mem
#check SimApprox.primaryB_mem
#print axioms SimApprox.primaryB_mem
#check SimApprox.primaryN_mem
#print axioms SimApprox.primaryN_mem
#check SimApprox.primaryScale_conj
#print axioms SimApprox.primaryScale_conj
#check SimApprox.primaryWeight_conj
#print axioms SimApprox.primaryWeight_conj
#check SimApprox.primaryCombination_real
#print axioms SimApprox.primaryCombination_real
#check SimApprox.primaryD_real
#print axioms SimApprox.primaryD_real
#check SimApprox.primaryInvD_real
#print axioms SimApprox.primaryInvD_real
#print SimApprox.primarySlice
#print axioms SimApprox.primarySlice
#print SimApprox.primaryEval
#print axioms SimApprox.primaryEval
#check SimApprox.primaryEval_base
#print axioms SimApprox.primaryEval_base
#check SimApprox.primarySlice_base
#print axioms SimApprox.primarySlice_base
#check SimApprox.primarySlice_mem
#print axioms SimApprox.primarySlice_mem
#check SimApprox.primaryEval_diag
#print axioms SimApprox.primaryEval_diag
#check SimApprox.primaryEval_conj
#print axioms SimApprox.primaryEval_conj
#check SimApprox.primarySlice_triangular
#print axioms SimApprox.primarySlice_triangular
#check SimApprox.primaryN_strict
#print axioms SimApprox.primaryN_strict
#check SimApprox.primaryN_prod_zero
#print axioms SimApprox.primaryN_prod_zero
#check SimApprox.real_mem_adjoin
#print axioms SimApprox.real_mem_adjoin
#check SimApprox.IsPrimarySystem.normalize
#print axioms SimApprox.IsPrimarySystem.normalize
#check SimApprox.IsPrimarySystem.centered
#print axioms SimApprox.IsPrimarySystem.centered
#check SimApprox.primaryD_real_adjoin
#print axioms SimApprox.primaryD_real_adjoin

-- SimApprox/Algebra/SiteBounds.lean
#print SimApprox.UniformModerate
#print axioms SimApprox.UniformModerate
#check SimApprox.UniformModerate.const
#print axioms SimApprox.UniformModerate.const
#check SimApprox.UniformModerate.mul
#print axioms SimApprox.UniformModerate.mul
#check SimApprox.UniformModerate.sqrt
#print axioms SimApprox.UniformModerate.sqrt
#check SimApprox.moderate_sum_fixed
#print axioms SimApprox.moderate_sum_fixed
#check SimApprox.uniformModerate_sum_le
#print axioms SimApprox.uniformModerate_sum_le
#check SimApprox.UniformModerate.norm_sum
#print axioms SimApprox.UniformModerate.norm_sum
#check SimApprox.uniform_primaryEval
#print axioms SimApprox.uniform_primaryEval
#check SimApprox.uniform_primaryScale
#print axioms SimApprox.uniform_primaryScale
#check SimApprox.uniform_primaryCombination
#print axioms SimApprox.uniform_primaryCombination
#check SimApprox.uniform_normalization
#print axioms SimApprox.uniform_normalization

-- SimApprox/Algebra/Radical.lean
#check SimApprox.primary_adjoin_triangular
#print axioms SimApprox.primary_adjoin_triangular
#print SimApprox.primaryCharacter
#print axioms SimApprox.primaryCharacter
#check SimApprox.primaryCharacter_apply
#print axioms SimApprox.primaryCharacter_apply
#check SimApprox.primaryCharacter_generator
#print axioms SimApprox.primaryCharacter_generator
#print SimApprox.primaryRadical
#print axioms SimApprox.primaryRadical
#check SimApprox.mem_primaryRadical_iff
#print axioms SimApprox.mem_primaryRadical_iff
#check SimApprox.IsPrimarySystem.radical_iff
#print axioms SimApprox.IsPrimarySystem.radical_iff
#check SimApprox.IsPrimarySystem.radical_strict
#print axioms SimApprox.IsPrimarySystem.radical_strict
#check SimApprox.IsPrimarySystem.strict_of_supported
#print axioms SimApprox.IsPrimarySystem.strict_of_supported
#check SimApprox.IsPrimarySystem.radical_prod_zero
#print axioms SimApprox.IsPrimarySystem.radical_prod_zero
#check SimApprox.IsPrimarySystem.radical_nilpotent
#print axioms SimApprox.IsPrimarySystem.radical_nilpotent
#check SimApprox.IsPrimarySystem.radical_pow_eq_bot
#print axioms SimApprox.IsPrimarySystem.radical_pow_eq_bot
#check SimApprox.IsPrimarySystem.radical_mul
#print axioms SimApprox.IsPrimarySystem.radical_mul
#check SimApprox.primaryCharacter_slice
#print axioms SimApprox.primaryCharacter_slice
#check SimApprox.IsPrimarySystem.primaryN_mem_radical
#print axioms SimApprox.IsPrimarySystem.primaryN_mem_radical

-- SimApprox/Extract/SliceAxes.lean
#print SimApprox.SliceLower
#print axioms SimApprox.SliceLower
#print SimApprox.siteSlice
#print axioms SimApprox.siteSlice
#print SimApprox.HasSliceContraction
#print axioms SimApprox.HasSliceContraction
#check SimApprox.SliceLower.finrank_range
#print axioms SimApprox.SliceLower.finrank_range
#check SimApprox.exists_good_slice_axes
#print axioms SimApprox.exists_good_slice_axes

-- SimApprox/Extract/SliceInput.lean
#print SimApprox.MoveBudget
#print axioms SimApprox.MoveBudget
#check SimApprox.MoveBudget.change
#print axioms SimApprox.MoveBudget.change
#print SimApprox.complementCoordinates
#print axioms SimApprox.complementCoordinates
#print SimApprox.referenceRows
#print axioms SimApprox.referenceRows
#check SimApprox.rank_move_referenceRows
#print axioms SimApprox.rank_move_referenceRows
#check SimApprox.referenceRows_budget
#print axioms SimApprox.referenceRows_budget
#check SimApprox.ReferenceCut.rows
#print axioms SimApprox.ReferenceCut.rows

-- SimApprox/Extract/SliceFamily.lean
#check SimApprox.siteSlice_sqF_le
#print axioms SimApprox.siteSlice_sqF_le
#check SimApprox.MoveBudget.fit_site
#print axioms SimApprox.MoveBudget.fit_site
#print SimApprox.sliceMatrixBound
#print axioms SimApprox.sliceMatrixBound
#print SimApprox.sliceErrorBound
#print axioms SimApprox.sliceErrorBound
#print SimApprox.SliceRelations
#print axioms SimApprox.SliceRelations
#check SimApprox.exists_slice_relations
#print axioms SimApprox.exists_slice_relations
#check SimApprox.ReferenceCut.sliceFamily
#print axioms SimApprox.ReferenceCut.sliceFamily

-- SimApprox/Extract/PairSlices.lean
#print SimApprox.blockSlice
#print axioms SimApprox.blockSlice
#check SimApprox.SliceRelations.block_error
#print axioms SimApprox.SliceRelations.block_error
#print SimApprox.pairCoord
#print axioms SimApprox.pairCoord
#print SimApprox.pairSlice
#print axioms SimApprox.pairSlice
#check SimApprox.SliceRelations.pair_left
#print axioms SimApprox.SliceRelations.pair_left
#check SimApprox.SliceRelations.pair_right
#print axioms SimApprox.SliceRelations.pair_right
#check SimApprox.SliceRelations.pair_product
#print axioms SimApprox.SliceRelations.pair_product

-- SimApprox/Extract/PairEstimate.lean
#check SimApprox.SliceRelations.pair_contraction
#print axioms SimApprox.SliceRelations.pair_contraction
#check SimApprox.SliceRelations.commutator
#print axioms SimApprox.SliceRelations.commutator

-- SimApprox/Extract/Packing.lean
#print SimApprox.SitePacking
#print axioms SimApprox.SitePacking
#check SimApprox.packing_or_cover
#print axioms SimApprox.packing_or_cover
#print SimApprox.pivotSites
#print axioms SimApprox.pivotSites
#check SimApprox.pivotSites_card
#print axioms SimApprox.pivotSites_card
#check SimApprox.pivotSites_disjoint
#print axioms SimApprox.pivotSites_disjoint
#print SimApprox.PivotPacking
#print axioms SimApprox.PivotPacking
#print SimApprox.MinorBudget
#print axioms SimApprox.MinorBudget
#check SimApprox.pivot_cover
#print axioms SimApprox.pivot_cover
#check SimApprox.minorBudget_above_rows
#print axioms SimApprox.minorBudget_above_rows

-- SimApprox/Extract/Selection.lean
#print SimApprox.RepeatedPivots
#print axioms SimApprox.RepeatedPivots
#check SimApprox.select_pivot_size
#print axioms SimApprox.select_pivot_size
#check SimApprox.repeated_pivots
#print axioms SimApprox.repeated_pivots

-- SimApprox/Extract/Interpolation.lean
#check SimApprox.det_entry_bound
#print axioms SimApprox.det_entry_bound
#print SimApprox.pivotCoeff
#print axioms SimApprox.pivotCoeff
#check SimApprox.pivotCoeff_bound
#print axioms SimApprox.pivotCoeff_bound
#check SimApprox.pivotCoeff_error
#print axioms SimApprox.pivotCoeff_error

-- SimApprox/Extract/Groups.lean
#print SimApprox.SpanGroups
#print axioms SimApprox.SpanGroups
#check SimApprox.repeated_groups
#print axioms SimApprox.repeated_groups

-- SimApprox/Extract/Repeated.lean
#check SimApprox.interpolated_commutator
#print axioms SimApprox.interpolated_commutator
#print SimApprox.generatorColumns
#print axioms SimApprox.generatorColumns
#check SimApprox.repeated_spans
#print axioms SimApprox.repeated_spans

-- SimApprox/Products/ArrayNorm.lean
#print SimApprox.Products.Mat
#print axioms SimApprox.Products.Mat
#print SimApprox.Products.arrayNorm
#print axioms SimApprox.Products.arrayNorm
#print SimApprox.Products.vecNorm
#print axioms SimApprox.Products.vecNorm
#check SimApprox.Products.arrayNorm_nonneg
#print axioms SimApprox.Products.arrayNorm_nonneg
#check SimApprox.Products.vecNorm_nonneg
#print axioms SimApprox.Products.vecNorm_nonneg
#check SimApprox.Products.arrayNorm_sq
#print axioms SimApprox.Products.arrayNorm_sq
#check SimApprox.Products.vecNorm_sq
#print axioms SimApprox.Products.vecNorm_sq
#check SimApprox.Products.arrayNorm_zero
#print axioms SimApprox.Products.arrayNorm_zero
#check SimApprox.Products.arrayNorm_empty
#print axioms SimApprox.Products.arrayNorm_empty
#check SimApprox.Products.arrayNorm_add_le
#print axioms SimApprox.Products.arrayNorm_add_le
#check SimApprox.Products.arrayNorm_sum_le
#print axioms SimApprox.Products.arrayNorm_sum_le
#print SimApprox.Products.consScalar
#print axioms SimApprox.Products.consScalar
#print SimApprox.Products.consMul
#print axioms SimApprox.Products.consMul
#check SimApprox.Products.arrayNorm_consScalar
#print axioms SimApprox.Products.arrayNorm_consScalar
#check SimApprox.Products.arrayNorm_consMul
#print axioms SimApprox.Products.arrayNorm_consMul
#check SimApprox.Products.arrayNorm_consScalar_sub
#print axioms SimApprox.Products.arrayNorm_consScalar_sub
#check SimApprox.Products.arrayNorm_consMul_sub
#print axioms SimApprox.Products.arrayNorm_consMul_sub

-- SimApprox/Products/Expansion.lean
#print SimApprox.Products.longProduct
#print axioms SimApprox.Products.longProduct
#print SimApprox.Products.componentProduct
#print axioms SimApprox.Products.componentProduct
#print SimApprox.Products.rest
#print axioms SimApprox.Products.rest
#print SimApprox.Products.Kills
#print axioms SimApprox.Products.Kills
#print SimApprox.Products.Component
#print axioms SimApprox.Products.Component
#check SimApprox.Products.Kills.restrict
#print axioms SimApprox.Products.Kills.restrict
#check SimApprox.Products.Kills.step
#print axioms SimApprox.Products.Kills.step
#check SimApprox.Products.Component.rest
#print axioms SimApprox.Products.Component.rest
#print SimApprox.Products.degree
#print axioms SimApprox.Products.degree
#check SimApprox.Products.degree_killed
#print axioms SimApprox.Products.degree_killed
#check SimApprox.Products.component_expansion
#print axioms SimApprox.Products.component_expansion

-- SimApprox/Products/Bounds.lean
#print SimApprox.Products.Bounds
#print axioms SimApprox.Products.Bounds
#print SimApprox.Products.Change
#print axioms SimApprox.Products.Change
#print SimApprox.Products.degreeBound
#print axioms SimApprox.Products.degreeBound
#print SimApprox.Products.componentBound
#print axioms SimApprox.Products.componentBound
#print SimApprox.Products.errorFactor
#print axioms SimApprox.Products.errorFactor
#check SimApprox.Products.degreeBound_nonneg
#print axioms SimApprox.Products.degreeBound_nonneg
#check SimApprox.Products.degreeBound_succ
#print axioms SimApprox.Products.degreeBound_succ
#check SimApprox.Products.componentBound_le
#print axioms SimApprox.Products.componentBound_le
#check SimApprox.Products.Bounds.tail
#print axioms SimApprox.Products.Bounds.tail
#check SimApprox.Products.Change.tail
#print axioms SimApprox.Products.Change.tail
#check SimApprox.Products.degree_norm_le
#print axioms SimApprox.Products.degree_norm_le
#check SimApprox.Products.degree_change_le
#print axioms SimApprox.Products.degree_change_le
#check SimApprox.Products.component_norm_le
#print axioms SimApprox.Products.component_norm_le
#check SimApprox.Products.component_change_le
#print axioms SimApprox.Products.component_change_le

-- SimApprox/Products/Uniform.lean
#print SimApprox.Products.Sites
#print axioms SimApprox.Products.Sites
#print SimApprox.Products.Sites.block
#print axioms SimApprox.Products.Sites.block
#print SimApprox.Products.Sites.Valid
#print axioms SimApprox.Products.Sites.Valid
#print SimApprox.Products.Sites.Bounded
#print axioms SimApprox.Products.Sites.Bounded
#print SimApprox.Products.Sites.Close
#print axioms SimApprox.Products.Sites.Close
#check SimApprox.Products.Sites.Valid.component
#print axioms SimApprox.Products.Sites.Valid.component
#check SimApprox.Products.Sites.Valid.bounds
#print axioms SimApprox.Products.Sites.Valid.bounds
#check SimApprox.Products.Sites.Close.change
#print axioms SimApprox.Products.Sites.Close.change
#check SimApprox.Products.Sites.Valid.block_eq_sum
#print axioms SimApprox.Products.Sites.Valid.block_eq_sum
#print SimApprox.Products.Sites.bound
#print axioms SimApprox.Products.Sites.bound
#check SimApprox.Products.Sites.block_norm_le
#print axioms SimApprox.Products.Sites.block_norm_le
#check SimApprox.Products.Sites.block_change_le
#print axioms SimApprox.Products.Sites.block_change_le
#check SimApprox.Products.moderate_bound
#print axioms SimApprox.Products.moderate_bound
#check SimApprox.Products.uniform_products
#print axioms SimApprox.Products.uniform_products
#check SimApprox.Products.uniform_products_change
#print axioms SimApprox.Products.uniform_products_change

-- SimApprox/Products/Stability.lean
#check SimApprox.Products.vecNorm_le_sum
#print axioms SimApprox.Products.vecNorm_le_sum
#check SimApprox.Products.vecNorm_sub_le
#print axioms SimApprox.Products.vecNorm_sub_le
#check SimApprox.Products.moderate_add_le
#print axioms SimApprox.Products.moderate_add_le
#check SimApprox.Products.small_add_le
#print axioms SimApprox.Products.small_add_le
#check SimApprox.Products.small_mul
#print axioms SimApprox.Products.small_mul
#check SimApprox.Products.small_sum_le
#print axioms SimApprox.Products.small_sum_le
#print SimApprox.Products.Stable
#print axioms SimApprox.Products.Stable
#check SimApprox.Products.Stable.same
#print axioms SimApprox.Products.Stable.same
#check SimApprox.Products.Stable.fixed
#print axioms SimApprox.Products.Stable.fixed
#check SimApprox.Products.Stable.const
#print axioms SimApprox.Products.Stable.const
#check SimApprox.Products.Stable.mul
#print axioms SimApprox.Products.Stable.mul
#check SimApprox.Products.Stable.sub
#print axioms SimApprox.Products.Stable.sub
#check SimApprox.Products.Stable.sum
#print axioms SimApprox.Products.Stable.sum
#check SimApprox.Products.Stable.inv_vecNorm
#print axioms SimApprox.Products.Stable.inv_vecNorm

-- SimApprox/Entropy/Coordinates.lean
#print SimApprox.gramEntropy
#print axioms SimApprox.gramEntropy
#print SimApprox.entropyAB
#print axioms SimApprox.entropyAB
#print SimApprox.entropyBC
#print axioms SimApprox.entropyBC
#print SimApprox.entropyB
#print axioms SimApprox.entropyB

-- SimApprox/Entropy/LogIntegral.lean
#print SimApprox.logKernel
#print axioms SimApprox.logKernel
#check SimApprox.logKernel_integrable
#print axioms SimApprox.logKernel_integrable
#check SimApprox.logKernel_integral
#print axioms SimApprox.logKernel_integral
#check SimApprox.logKernel_sum_integral
#print axioms SimApprox.logKernel_sum_integral
#check SimApprox.log_sum_le_of_resolvent
#print axioms SimApprox.log_sum_le_of_resolvent

-- SimApprox/Entropy/Variational.lean
#print SimApprox.GramBasis
#print axioms SimApprox.GramBasis
#print SimApprox.relativeTest
#print axioms SimApprox.relativeTest
#check SimApprox.exists_gramBasis
#print axioms SimApprox.exists_gramBasis
#check SimApprox.GramBasis.nonneg
#print axioms SimApprox.GramBasis.nonneg
#check SimApprox.GramBasis.sqF
#print axioms SimApprox.GramBasis.sqF
#check SimApprox.GramBasis.energy
#print axioms SimApprox.GramBasis.energy
#check SimApprox.GramBasis.mass
#print axioms SimApprox.GramBasis.mass
#check SimApprox.relativeTest_max
#print axioms SimApprox.relativeTest_max
#print SimApprox.overlapWeight
#print axioms SimApprox.overlapWeight
#print SimApprox.basisRelativeEntropy
#print axioms SimApprox.basisRelativeEntropy
#check SimApprox.overlapWeight_row
#print axioms SimApprox.overlapWeight_row
#check SimApprox.overlapWeight_column
#print axioms SimApprox.overlapWeight_column
#check SimApprox.overlapWeight_mass
#print axioms SimApprox.overlapWeight_mass
#check SimApprox.basisRelativeEntropy_eq
#print axioms SimApprox.basisRelativeEntropy_eq
#check SimApprox.overlapWeight_support
#print axioms SimApprox.overlapWeight_support
#check SimApprox.basisRelativeEntropy_le
#print axioms SimApprox.basisRelativeEntropy_le

-- SimApprox/Entropy/Marginal.lean
#print SimApprox.rightMarginal
#print axioms SimApprox.rightMarginal
#print SimApprox.copyLeft
#print axioms SimApprox.copyLeft
#check SimApprox.copyLeft_adj
#print axioms SimApprox.copyLeft_adj
#check SimApprox.copyLeft_action
#print axioms SimApprox.copyLeft_action
#check SimApprox.copyLeft_mul
#print axioms SimApprox.copyLeft_mul
#check SimApprox.copyLeft_diagonal
#print axioms SimApprox.copyLeft_diagonal
#check SimApprox.copyLeft_one
#print axioms SimApprox.copyLeft_one
#check SimApprox.GramBasis.copy
#print axioms SimApprox.GramBasis.copy
#check SimApprox.marginal_row_mass
#print axioms SimApprox.marginal_row_mass
#check SimApprox.marginal_support
#print axioms SimApprox.marginal_support
#check SimApprox.marginal_relativeEntropy
#print axioms SimApprox.marginal_relativeEntropy
#check SimApprox.marginal_entropy_le
#print axioms SimApprox.marginal_entropy_le

-- SimApprox/Entropy/Strong.lean
#print SimApprox.liftTest
#print axioms SimApprox.liftTest
#check SimApprox.liftTest_adj
#print axioms SimApprox.liftTest_adj
#check SimApprox.liftTest_action
#print axioms SimApprox.liftTest_action
#check SimApprox.liftTest_AB
#print axioms SimApprox.liftTest_AB
#check SimApprox.matrixSqF_entropyAB
#print axioms SimApprox.matrixSqF_entropyAB
#check SimApprox.liftTest_marginal
#print axioms SimApprox.liftTest_marginal
#check SimApprox.relativeTest_lift
#print axioms SimApprox.relativeTest_lift
#check SimApprox.strong_subadditivity
#print axioms SimApprox.strong_subadditivity

-- SimApprox/Entropy/Normalize.lean
#check SimApprox.gramEntropy_cut
#print axioms SimApprox.gramEntropy_cut
#check SimApprox.spectralEntropy_from_gram
#print axioms SimApprox.spectralEntropy_from_gram

-- SimApprox/Entropy/Regroup.lean
#check SimApprox.cut_strong_subadditivity
#print axioms SimApprox.cut_strong_subadditivity
#check SimApprox.logarithmic_tests
#print axioms SimApprox.logarithmic_tests

-- SimApprox/Extract/SliceSequence.lean
#print SimApprox.SliceStage
#print axioms SimApprox.SliceStage
#print SimApprox.SliceStage.EntryBounds
#print axioms SimApprox.SliceStage.EntryBounds
#check SimApprox.SliceStage.entry_bounds
#print axioms SimApprox.SliceStage.entry_bounds
#check SimApprox.reference_slices
#print axioms SimApprox.reference_slices

-- SimApprox/Products/Envelopes.lean
#check SimApprox.Products.stable_envelopes
#print axioms SimApprox.Products.stable_envelopes
#print SimApprox.Products.StableSites
#print axioms SimApprox.Products.StableSites
#check SimApprox.Products.StableSites.envelopes
#print axioms SimApprox.Products.StableSites.envelopes
#check SimApprox.Products.StableSites.products
#print axioms SimApprox.Products.StableSites.products

-- SimApprox/Products/Normalized.lean
#print SimApprox.Products.Laws
#print axioms SimApprox.Products.Laws
#check SimApprox.Products.laws_of_primary
#print axioms SimApprox.Products.laws_of_primary
#check SimApprox.Products.combinations_zero
#print axioms SimApprox.Products.combinations_zero
#print SimApprox.Products.normalizedSites
#print axioms SimApprox.Products.normalizedSites
#check SimApprox.Products.normalized_centered_span
#print axioms SimApprox.Products.normalized_centered_span
#check SimApprox.Products.normalized_valid
#print axioms SimApprox.Products.normalized_valid

-- SimApprox/Products/Recompute.lean
#print SimApprox.Products.Perturbation
#print axioms SimApprox.Products.Perturbation
#check SimApprox.Products.Perturbation.stable
#print axioms SimApprox.Products.Perturbation.stable
#check SimApprox.Products.stable_evaluation
#print axioms SimApprox.Products.stable_evaluation
#check SimApprox.Products.stable_slice
#print axioms SimApprox.Products.stable_slice
#check SimApprox.Products.stable_normalization
#print axioms SimApprox.Products.stable_normalization
#check SimApprox.Products.recomputed_products
#print axioms SimApprox.Products.recomputed_products

-- SimApprox/Core/Letters.lean
#print SimApprox.ReadsGroups
#print axioms SimApprox.ReadsGroups
#print SimApprox.readLetter
#print axioms SimApprox.readLetter
#print SimApprox.readProduct
#print axioms SimApprox.readProduct
#check SimApprox.readProduct_constant
#print axioms SimApprox.readProduct_constant
#print SimApprox.ReadsGroups.select
#print axioms SimApprox.ReadsGroups.select
#print SimApprox.letterCoeff
#print axioms SimApprox.letterCoeff
#print SimApprox.letterRows
#print axioms SimApprox.letterRows
#check SimApprox.contract_letterRows
#print axioms SimApprox.contract_letterRows
#check SimApprox.letterRows_row_bound
#print axioms SimApprox.letterRows_row_bound
#check SimApprox.matrixSqF_letterRows_le
#print axioms SimApprox.matrixSqF_letterRows_le
#check SimApprox.moderate_letterRows
#print axioms SimApprox.moderate_letterRows
#check SimApprox.SpanGroups.readLetter
#print axioms SimApprox.SpanGroups.readLetter
#check SimApprox.wordReadout_letters
#print axioms SimApprox.wordReadout_letters

-- SimApprox/Core/Recovered.lean
#check SimApprox.primary_pair_separator
#print axioms SimApprox.primary_pair_separator
#check SimApprox.recovered_projection_mem
#print axioms SimApprox.recovered_projection_mem

-- SimApprox/Core/Persistence.lean
#check SimApprox.projection_sqF_ge_one
#print axioms SimApprox.projection_sqF_ge_one
#check SimApprox.projection_persists
#print axioms SimApprox.projection_persists
#check SimApprox.separation_persists
#print axioms SimApprox.separation_persists
#check SimApprox.primary_persists
#print axioms SimApprox.primary_persists

-- SimApprox/Extract/SliceGenerators.lean
#print SimApprox.SliceStage.Label
#print axioms SimApprox.SliceStage.Label
#print SimApprox.SliceStage.generator
#print axioms SimApprox.SliceStage.generator
#print SimApprox.SliceStage.site
#print axioms SimApprox.SliceStage.site
#check SimApprox.SliceStage.site_card
#print axioms SimApprox.SliceStage.site_card
#check SimApprox.SliceStage.generator_bound
#print axioms SimApprox.SliceStage.generator_bound
#check SimApprox.SliceStage.generator_commutator
#print axioms SimApprox.SliceStage.generator_commutator
#check SimApprox.reference_repeated_spans
#print axioms SimApprox.reference_repeated_spans

-- SimApprox/Products/Inverse.lean
#print SimApprox.Products.Sites.Commuting
#print axioms SimApprox.Products.Sites.Commuting
#print SimApprox.Products.Sites.K
#print axioms SimApprox.Products.Sites.K
#print SimApprox.Products.Sites.J
#print axioms SimApprox.Products.Sites.J
#print SimApprox.Products.Sites.invJ
#print axioms SimApprox.Products.Sites.invJ
#print SimApprox.Products.Sites.correction
#print axioms SimApprox.Products.Sites.correction
#check SimApprox.Products.Sites.Valid.N_eq
#print axioms SimApprox.Products.Sites.Valid.N_eq
#check SimApprox.Products.Sites.Valid.K_right
#print axioms SimApprox.Products.Sites.Valid.K_right
#check SimApprox.Products.Sites.Valid.K_left
#print axioms SimApprox.Products.Sites.Valid.K_left
#check SimApprox.Products.Sites.Valid.J_eq
#print axioms SimApprox.Products.Sites.Valid.J_eq
#check SimApprox.Products.Sites.Valid.K_prod_zero
#print axioms SimApprox.Products.Sites.Valid.K_prod_zero
#check SimApprox.Products.Sites.Valid.K_pow_zero
#print axioms SimApprox.Products.Sites.Valid.K_pow_zero
#check SimApprox.Products.Sites.Valid.invJ_right
#print axioms SimApprox.Products.Sites.Valid.invJ_right
#check SimApprox.Products.Sites.Valid.invJ_left
#print axioms SimApprox.Products.Sites.Valid.invJ_left
#check SimApprox.Products.Sites.Valid.J_mul_invJ
#print axioms SimApprox.Products.Sites.Valid.J_mul_invJ
#check SimApprox.Products.Sites.Valid.invJ_mul_J
#print axioms SimApprox.Products.Sites.Valid.invJ_mul_J
#check SimApprox.Products.Sites.Valid.correction_eq
#print axioms SimApprox.Products.Sites.Valid.correction_eq
#check SimApprox.Products.Sites.Valid.commute_K
#print axioms SimApprox.Products.Sites.Valid.commute_K
#check SimApprox.Products.Sites.Valid.commute_invJ
#print axioms SimApprox.Products.Sites.Valid.commute_invJ
#check SimApprox.Products.Sites.Commuting.pp
#print axioms SimApprox.Products.Sites.Commuting.pp
#check SimApprox.Products.Sites.Commuting.p_invJ
#print axioms SimApprox.Products.Sites.Commuting.p_invJ
#check SimApprox.Products.Sites.Commuting.b_invJ
#print axioms SimApprox.Products.Sites.Commuting.b_invJ
#check SimApprox.Products.Sites.Commuting.invJ_invJ
#print axioms SimApprox.Products.Sites.Commuting.invJ_invJ
#check SimApprox.Products.Sites.Commuting.correction_prod_zero
#print axioms SimApprox.Products.Sites.Commuting.correction_prod_zero

-- SimApprox/Products/Dual.lean
#check SimApprox.Products.normalized_commuting
#print axioms SimApprox.Products.normalized_commuting
#print SimApprox.Products.Sites.inverseSites
#print axioms SimApprox.Products.Sites.inverseSites
#print SimApprox.Products.Sites.dual
#print axioms SimApprox.Products.Sites.dual
#check SimApprox.Products.Sites.Commuting.invJ_mul_proj
#print axioms SimApprox.Products.Sites.Commuting.invJ_mul_proj
#check SimApprox.Products.Sites.Commuting.inverseSites_mul_proj
#print axioms SimApprox.Products.Sites.Commuting.inverseSites_mul_proj
#check SimApprox.Products.Sites.Commuting.inverseSites_comm
#print axioms SimApprox.Products.Sites.Commuting.inverseSites_comm
#check SimApprox.Products.Sites.Commuting.inverseSites_valid
#print axioms SimApprox.Products.Sites.Commuting.inverseSites_valid
#check SimApprox.Products.Sites.Commuting.dual_valid
#print axioms SimApprox.Products.Sites.Commuting.dual_valid
#check SimApprox.Products.Sites.Commuting.b_dual
#print axioms SimApprox.Products.Sites.Commuting.b_dual
#check SimApprox.Products.Sites.Commuting.resolution
#print axioms SimApprox.Products.Sites.Commuting.resolution

-- SimApprox/Products/Frobenius.lean
#print SimApprox.Products.frob
#print axioms SimApprox.Products.frob
#print SimApprox.Products.rowNorm
#print axioms SimApprox.Products.rowNorm
#check SimApprox.Products.frob_nonneg
#print axioms SimApprox.Products.frob_nonneg
#check SimApprox.Products.rowNorm_nonneg
#print axioms SimApprox.Products.rowNorm_nonneg
#check SimApprox.Products.frob_sq
#print axioms SimApprox.Products.frob_sq
#check SimApprox.Products.rowNorm_sq
#print axioms SimApprox.Products.rowNorm_sq
#check SimApprox.Products.frob_mul
#print axioms SimApprox.Products.frob_mul
#check SimApprox.Products.frob_smul
#print axioms SimApprox.Products.frob_smul
#check SimApprox.Products.frob_neg
#print axioms SimApprox.Products.frob_neg
#check SimApprox.Products.frob_add
#print axioms SimApprox.Products.frob_add
#check SimApprox.Products.rowNorm_add
#print axioms SimApprox.Products.rowNorm_add
#check SimApprox.Products.rowNorm_triangle
#print axioms SimApprox.Products.rowNorm_triangle
#check SimApprox.Products.frob_sum
#print axioms SimApprox.Products.frob_sum
#check SimApprox.Products.frob_scalar_contraction
#print axioms SimApprox.Products.frob_scalar_contraction
#print SimApprox.Products.contractRows
#print axioms SimApprox.Products.contractRows
#check SimApprox.Products.frob_contract
#print axioms SimApprox.Products.frob_contract
#check SimApprox.Products.rowNorm_restore
#print axioms SimApprox.Products.rowNorm_restore
#check SimApprox.Products.arrayNorm_smul
#print axioms SimApprox.Products.arrayNorm_smul

-- SimApprox/Products/DualBounds.lean
#check SimApprox.Products.Sites.Valid.K_bound
#print axioms SimApprox.Products.Sites.Valid.K_bound
#check SimApprox.Products.Sites.Valid.invJ_bound
#print axioms SimApprox.Products.Sites.Valid.invJ_bound
#print SimApprox.Products.Sites.inverseBound
#print axioms SimApprox.Products.Sites.inverseBound
#check SimApprox.Products.Sites.Valid.inverseSites_bounded
#print axioms SimApprox.Products.Sites.Valid.inverseSites_bounded
#check SimApprox.Products.Sites.Valid.dual_bounded
#print axioms SimApprox.Products.Sites.Valid.dual_bounded
#check SimApprox.Products.Sites.moderate_inverseBound
#print axioms SimApprox.Products.Sites.moderate_inverseBound
#check SimApprox.Products.Sites.Commuting.inverse_product_bound
#print axioms SimApprox.Products.Sites.Commuting.inverse_product_bound

-- SimApprox/Products/Projection.lean
#print SimApprox.Products.Rows
#print axioms SimApprox.Products.Rows
#print SimApprox.Products.prepend
#print axioms SimApprox.Products.prepend
#print SimApprox.Products.pack
#print axioms SimApprox.Products.pack
#print SimApprox.Products.pick
#print axioms SimApprox.Products.pick
#check SimApprox.Products.pick_mul
#print axioms SimApprox.Products.pick_mul
#check SimApprox.Products.pick_sum
#print axioms SimApprox.Products.pick_sum
#check SimApprox.Products.pick_pack
#print axioms SimApprox.Products.pick_pack
#check SimApprox.Products.pick_ext
#print axioms SimApprox.Products.pick_ext
#check SimApprox.Products.update_prepend_zero
#print axioms SimApprox.Products.update_prepend_zero
#check SimApprox.Products.update_prepend_succ
#print axioms SimApprox.Products.update_prepend_succ
#check SimApprox.Products.rowNorm_pack
#print axioms SimApprox.Products.rowNorm_pack
#print SimApprox.Products.Sites.projectAt
#print axioms SimApprox.Products.Sites.projectAt
#print SimApprox.Products.Sites.coefficient
#print axioms SimApprox.Products.Sites.coefficient
#print SimApprox.Products.Sites.project
#print axioms SimApprox.Products.Sites.project
#check SimApprox.Products.Sites.project_sub
#print axioms SimApprox.Products.Sites.project_sub
#check SimApprox.Products.Sites.projectAt_sub
#print axioms SimApprox.Products.Sites.projectAt_sub
#check SimApprox.Products.Sites.pack_projectAt
#print axioms SimApprox.Products.Sites.pack_projectAt
#check SimApprox.Products.Sites.block_prepend
#print axioms SimApprox.Products.Sites.block_prepend
#check SimApprox.Products.Sites.coefficient_succ
#print axioms SimApprox.Products.Sites.coefficient_succ
#check SimApprox.Products.Sites.Commuting.b_dual_block
#print axioms SimApprox.Products.Sites.Commuting.b_dual_block
#check SimApprox.Products.Sites.Commuting.pack_project
#print axioms SimApprox.Products.Sites.Commuting.pack_project
#check SimApprox.Products.Sites.Commuting.projectAt_fixes
#print axioms SimApprox.Products.Sites.Commuting.projectAt_fixes

-- SimApprox/Products/Telescope.lean
#check SimApprox.Products.Sites.coefficient_le
#print axioms SimApprox.Products.Sites.coefficient_le
#check SimApprox.Products.Sites.project_le
#print axioms SimApprox.Products.Sites.project_le
#check SimApprox.Products.Sites.project_empty
#print axioms SimApprox.Products.Sites.project_empty
#check SimApprox.Products.Sites.Commuting.telescope
#print axioms SimApprox.Products.Sites.Commuting.telescope
#check SimApprox.Products.Sites.Commuting.simultaneous
#print axioms SimApprox.Products.Sites.Commuting.simultaneous

-- SimApprox/Products/Joint.lean
#print SimApprox.Products.Sites.characterBlock
#print axioms SimApprox.Products.Sites.characterBlock
#print SimApprox.Products.Sites.jointMatrix
#print axioms SimApprox.Products.Sites.jointMatrix
#print SimApprox.Products.Sites.jointValue
#print axioms SimApprox.Products.Sites.jointValue
#check SimApprox.Products.Sites.Valid.character_unit
#print axioms SimApprox.Products.Sites.Valid.character_unit
#check SimApprox.Products.Sites.Valid.exists_joint
#print axioms SimApprox.Products.Sites.Valid.exists_joint
#check SimApprox.Products.Sites.Valid.joint_nil
#print axioms SimApprox.Products.Sites.Valid.joint_nil
#print SimApprox.Products.Sites.jointInverse
#print axioms SimApprox.Products.Sites.jointInverse
#check SimApprox.Products.Sites.Valid.joint_mul_inverse
#print axioms SimApprox.Products.Sites.Valid.joint_mul_inverse

-- SimApprox/Products/JointBounds.lean
#check SimApprox.Products.Sites.jointMatrix_empty
#print axioms SimApprox.Products.Sites.jointMatrix_empty
#check SimApprox.Products.Sites.jointMatrix_mem
#print axioms SimApprox.Products.Sites.jointMatrix_mem
#check SimApprox.Products.Sites.frob_jointMatrix_le
#print axioms SimApprox.Products.Sites.frob_jointMatrix_le
#check SimApprox.Products.moderate_jointInverse
#print axioms SimApprox.Products.moderate_jointInverse
#check SimApprox.Products.joint_contraction
#print axioms SimApprox.Products.joint_contraction

-- SimApprox/Core/LetterSites.lean
#print SimApprox.letterSites
#print axioms SimApprox.letterSites
#check SimApprox.letterSites_card
#print axioms SimApprox.letterSites_card
#check SimApprox.site_subset_letterSites
#print axioms SimApprox.site_subset_letterSites
#check SimApprox.SpanGroups.letterSites_disjoint
#print axioms SimApprox.SpanGroups.letterSites_disjoint
#check SimApprox.SpanGroups.letterSites_available
#print axioms SimApprox.SpanGroups.letterSites_available
#check SimApprox.SpanGroups.letterSites_halves
#print axioms SimApprox.SpanGroups.letterSites_halves
#print SimApprox.SiteLetter
#print axioms SimApprox.SiteLetter
#check SimApprox.readsGroups_of_sites
#print axioms SimApprox.readsGroups_of_sites
#check SimApprox.SpanGroups.readsGroups
#print axioms SimApprox.SpanGroups.readsGroups

-- SimApprox/Core/LetterBounds.lean
#print SimApprox.ReadEstimate
#print axioms SimApprox.ReadEstimate
#check SimApprox.ReadEstimate.refl
#print axioms SimApprox.ReadEstimate.refl
#check SimApprox.ReadEstimate.actual
#print axioms SimApprox.ReadEstimate.actual
#check SimApprox.ReadEstimate.mul
#print axioms SimApprox.ReadEstimate.mul
#check SimApprox.ReadEstimate.of_entries
#print axioms SimApprox.ReadEstimate.of_entries
#check SimApprox.ReadEstimate.ordered
#print axioms SimApprox.ReadEstimate.ordered
#check SimApprox.readProduct_estimate
#print axioms SimApprox.readProduct_estimate
#check SimApprox.readLetter_estimate
#print axioms SimApprox.readLetter_estimate
#check SimApprox.contract_letterRows_estimate
#print axioms SimApprox.contract_letterRows_estimate

-- SimApprox/Core/ReadoutBounds.lean
#check SimApprox.sum_coreCoord_sq
#print axioms SimApprox.sum_coreCoord_sq
#check SimApprox.sum_coreCoord_dot_le
#print axioms SimApprox.sum_coreCoord_dot_le
#print SimApprox.readoutError
#print axioms SimApprox.readoutError
#check SimApprox.small_readoutError
#print axioms SimApprox.small_readoutError
#check SimApprox.coreMatrix_readout_error
#print axioms SimApprox.coreMatrix_readout_error
#check SimApprox.coreMatrix_readout_approx
#print axioms SimApprox.coreMatrix_readout_approx
#print SimApprox.HasWordReadout
#print axioms SimApprox.HasWordReadout
#check SimApprox.hasWordReadout_of_letters
#print axioms SimApprox.hasWordReadout_of_letters
#check SimApprox.entry_le_sqrt_error
#print axioms SimApprox.entry_le_sqrt_error
#check SimApprox.two_sided_readout_sq
#print axioms SimApprox.two_sided_readout_sq
#check SimApprox.two_sided_readout
#print axioms SimApprox.two_sided_readout

-- SimApprox/Core/Equations.lean
#print SimApprox.PrimaryEqIndex
#print axioms SimApprox.PrimaryEqIndex
#print SimApprox.PrimaryReality
#print axioms SimApprox.PrimaryReality
#print SimApprox.primaryResidual
#print axioms SimApprox.primaryResidual
#check SimApprox.primaryResidual_zero_iff
#print axioms SimApprox.primaryResidual_zero_iff
#check SimApprox.polynomial_primaryResidual
#print axioms SimApprox.polynomial_primaryResidual

-- SimApprox/Core/Tuple.lean
#print SimApprox.CoreTuple
#print axioms SimApprox.CoreTuple
#print SimApprox.CoreTuple.Index
#print axioms SimApprox.CoreTuple.Index
#print SimApprox.CoreTuple.pack
#print axioms SimApprox.CoreTuple.pack
#print SimApprox.CoreTuple.unpack
#print axioms SimApprox.CoreTuple.unpack
#check SimApprox.CoreTuple.unpack_pack
#print axioms SimApprox.CoreTuple.unpack_pack
#check SimApprox.CoreTuple.pack_unpack
#print axioms SimApprox.CoreTuple.pack_unpack
#print SimApprox.CoreTuple.realVars
#print axioms SimApprox.CoreTuple.realVars
#print SimApprox.CoreTuple.IsReal
#print axioms SimApprox.CoreTuple.IsReal
#check SimApprox.CoreTuple.isReal_iff
#print axioms SimApprox.CoreTuple.isReal_iff
#print SimApprox.CoreTuple.Valid
#print axioms SimApprox.CoreTuple.Valid
#check SimApprox.CoreTuple.moderate_pack
#print axioms SimApprox.CoreTuple.moderate_pack

-- SimApprox/Core/Simultaneous.lean
#check SimApprox.CoreTuple.repair
#print axioms SimApprox.CoreTuple.repair

-- SimApprox/Core/Pad.lean
#print SimApprox.Padding
#print axioms SimApprox.Padding
#print SimApprox.paddingOfCard
#print axioms SimApprox.paddingOfCard
#print SimApprox.CoreTuple.rows
#print axioms SimApprox.CoreTuple.rows
#check SimApprox.CoreTuple.Valid.rows
#print axioms SimApprox.CoreTuple.Valid.rows
#print SimApprox.CoreTuple.Pattern
#print axioms SimApprox.CoreTuple.Pattern
#print SimApprox.CoreTuple.pattern
#print axioms SimApprox.CoreTuple.pattern
#print SimApprox.CoreTuple.Approx
#print axioms SimApprox.CoreTuple.Approx
#check SimApprox.CoreTuple.pad_approx
#print axioms SimApprox.CoreTuple.pad_approx
#check SimApprox.CoreTuple.unpad_rank
#print axioms SimApprox.CoreTuple.unpad_rank

-- SimApprox/Core/Patterns.lean
#check SimApprox.CoreTuple.repair_patterns
#print axioms SimApprox.CoreTuple.repair_patterns

-- SimApprox/Core/Labels.lean
#print SimApprox.CutTuple
#print axioms SimApprox.CutTuple
#print SimApprox.cutPadding
#print axioms SimApprox.cutPadding
#print SimApprox.CoreTuple.cutPattern
#print axioms SimApprox.CoreTuple.cutPattern
#print SimApprox.CoreTuple.cuts
#print axioms SimApprox.CoreTuple.cuts
#print SimApprox.CoreTuple.padded
#print axioms SimApprox.CoreTuple.padded
#print SimApprox.CoreTuple.restored
#print axioms SimApprox.CoreTuple.restored
#check SimApprox.CoreTuple.pad_cuts
#print axioms SimApprox.CoreTuple.pad_cuts
#check SimApprox.CoreTuple.restore_cuts
#print axioms SimApprox.CoreTuple.restore_cuts
#check SimApprox.entry_le_frob
#print axioms SimApprox.entry_le_frob
#check SimApprox.frob_unpad_le
#print axioms SimApprox.frob_unpad_le

-- SimApprox/Core/RepairCuts.lean
#check SimApprox.small_frob_fixed
#print axioms SimApprox.small_frob_fixed
#check SimApprox.CoreTuple.repair_cuts
#print axioms SimApprox.CoreTuple.repair_cuts

-- SimApprox/Extract/SliceSequence.lean
#check SimApprox.slice_scale_bounds
#print axioms SimApprox.slice_scale_bounds

-- SimApprox/Products/Single.lean
#check SimApprox.Products.Sites.single_block
#print axioms SimApprox.Products.Sites.single_block
#check SimApprox.Products.Sites.projectAt_le
#print axioms SimApprox.Products.Sites.projectAt_le
#check SimApprox.Products.Sites.Commuting.projectAt_idempotent
#print axioms SimApprox.Products.Sites.Commuting.projectAt_idempotent
#check SimApprox.Products.Sites.Commuting.projectAt_commute
#print axioms SimApprox.Products.Sites.Commuting.projectAt_commute
#check SimApprox.Products.Sites.Commuting.projectAt_defect_le
#print axioms SimApprox.Products.Sites.Commuting.projectAt_defect_le
#check SimApprox.Products.normalized_rows
#print axioms SimApprox.Products.normalized_rows

-- SimApprox/Products/JointDet.lean
#check SimApprox.Products.Sites.Valid.joint_diagonal
#print axioms SimApprox.Products.Sites.Valid.joint_diagonal
#check SimApprox.Products.Sites.Valid.joint_det_lower
#print axioms SimApprox.Products.Sites.Valid.joint_det_lower

-- SimApprox/Products/UnitStability.lean
#check SimApprox.Products.frob_inverse_estimate
#print axioms SimApprox.Products.frob_inverse_estimate
#print SimApprox.Products.StableUnit
#print axioms SimApprox.Products.StableUnit
#check SimApprox.Products.StableUnit.subseq
#print axioms SimApprox.Products.StableUnit.subseq
#check SimApprox.Products.StableUnit.changed
#print axioms SimApprox.Products.StableUnit.changed
#check SimApprox.Products.moderate_frob_mul
#print axioms SimApprox.Products.moderate_frob_mul
#check SimApprox.Products.StableUnit.mul
#print axioms SimApprox.Products.StableUnit.mul
#check SimApprox.Products.StableUnit.inverse
#print axioms SimApprox.Products.StableUnit.inverse

-- SimApprox/Products/BlockStability.lean
#check SimApprox.Products.uniform_frob
#print axioms SimApprox.Products.uniform_frob
#print SimApprox.Products.Sites.baseBlock
#print axioms SimApprox.Products.Sites.baseBlock
#print SimApprox.Products.Sites.GoodJoint
#print axioms SimApprox.Products.Sites.GoodJoint
#check SimApprox.Products.Sites.Valid.exists_goodJoint
#print axioms SimApprox.Products.Sites.Valid.exists_goodJoint
#check SimApprox.Products.Sites.frob_jointMatrix_sub_le
#print axioms SimApprox.Products.Sites.frob_jointMatrix_sub_le
#check SimApprox.Products.StableSites.baseBlock
#print axioms SimApprox.Products.StableSites.baseBlock
#check SimApprox.Products.StableSites.jointMatrix
#print axioms SimApprox.Products.StableSites.jointMatrix

-- SimApprox/Products/CoreFactor.lean
#print SimApprox.Products.Sites.coreFactor
#print axioms SimApprox.Products.Sites.coreFactor
#check SimApprox.Products.Sites.baseBlock_mem
#print axioms SimApprox.Products.Sites.baseBlock_mem
#check SimApprox.Products.Sites.coreFactor_mem
#print axioms SimApprox.Products.Sites.coreFactor_mem
#check SimApprox.Products.normalized_base_units
#print axioms SimApprox.Products.normalized_base_units
#check SimApprox.Products.stable_coreFactor
#print axioms SimApprox.Products.stable_coreFactor
#check SimApprox.Products.exists_coreFactor
#print axioms SimApprox.Products.exists_coreFactor

-- SimApprox/Products/Simultaneous.lean
#check SimApprox.Products.simultaneous_rows
#print axioms SimApprox.Products.simultaneous_rows
#print SimApprox.Products.fromBase
#print axioms SimApprox.Products.fromBase
#check SimApprox.Products.simultaneous_slices
#print axioms SimApprox.Products.simultaneous_slices

-- SimApprox/Products/Real.lean
#check SimApprox.Products.Sites.block_real
#print axioms SimApprox.Products.Sites.block_real
#print SimApprox.Products.Sites.RealData
#print axioms SimApprox.Products.Sites.RealData
#check SimApprox.Products.Sites.RealData.invJ
#print axioms SimApprox.Products.Sites.RealData.invJ
#check SimApprox.Products.Sites.RealData.dual_site
#print axioms SimApprox.Products.Sites.RealData.dual_site
#check SimApprox.Products.Sites.RealData.coefficient
#print axioms SimApprox.Products.Sites.RealData.coefficient
#check SimApprox.Products.normalized_real
#print axioms SimApprox.Products.normalized_real
#check SimApprox.Products.normalized_coefficient_real
#print axioms SimApprox.Products.normalized_coefficient_real

-- SimApprox/Products/SliceRows.lean
#print SimApprox.Products.sliceRows
#print axioms SimApprox.Products.sliceRows
#print SimApprox.Products.sliceOrder
#print axioms SimApprox.Products.sliceOrder
#check SimApprox.Products.sliceOrder_update
#print axioms SimApprox.Products.sliceOrder_update
#check SimApprox.Products.sliceRows_real
#print axioms SimApprox.Products.sliceRows_real
#check SimApprox.Products.sliceRows_norm
#print axioms SimApprox.Products.sliceRows_norm
#check SimApprox.Products.sliceRows_defect
#print axioms SimApprox.Products.sliceRows_defect
#check SimApprox.Products.sliceRows_defect_le
#print axioms SimApprox.Products.sliceRows_defect_le

-- SimApprox/Products/SliceErrors.lean
#check SimApprox.Products.uniform_primarySlice_error
#print axioms SimApprox.Products.uniform_primarySlice_error
#check SimApprox.Products.uniform_arrayNorm
#print axioms SimApprox.Products.uniform_arrayNorm
#check SimApprox.Products.moderate_sliceRows
#print axioms SimApprox.Products.moderate_sliceRows
#check SimApprox.Products.uniform_sliceRows
#print axioms SimApprox.Products.uniform_sliceRows

-- SimApprox/Products/Fitted.lean
#check SimApprox.Products.simultaneous_fitted
#print axioms SimApprox.Products.simultaneous_fitted

-- SimApprox/Products/Oblique.lean
#check SimApprox.Products.Sites.coefficient_empty
#print axioms SimApprox.Products.Sites.coefficient_empty
#check SimApprox.Products.Sites.Commuting.project_steps
#print axioms SimApprox.Products.Sites.Commuting.project_steps
#check SimApprox.Products.Sites.Commuting.projectAt_formula
#print axioms SimApprox.Products.Sites.Commuting.projectAt_formula
#check SimApprox.Products.Sites.Commuting.dual_block_component
#print axioms SimApprox.Products.Sites.Commuting.dual_block_component
#check SimApprox.Products.Sites.Commuting.coefficient_component
#print axioms SimApprox.Products.Sites.Commuting.coefficient_component
#check SimApprox.Products.Sites.Commuting.coefficient_formula
#print axioms SimApprox.Products.Sites.Commuting.coefficient_formula
#check SimApprox.Products.Sites.Valid.component_contraction_le
#print axioms SimApprox.Products.Sites.Valid.component_contraction_le

-- SimApprox/Products/MoorePenrose.lean
#print SimApprox.sliceDagger
#print axioms SimApprox.sliceDagger
#check SimApprox.SliceLower.dagger_left
#print axioms SimApprox.SliceLower.dagger_left
#check SimApprox.sliceDagger_hermitian
#print axioms SimApprox.sliceDagger_hermitian
#check SimApprox.SliceLower.moore_penrose
#print axioms SimApprox.SliceLower.moore_penrose
#check SimApprox.SliceLower.dagger_idem
#print axioms SimApprox.SliceLower.dagger_idem
#check SimApprox.SliceLower.least_squares
#print axioms SimApprox.SliceLower.least_squares
#check SimApprox.SliceLower.dagger_bound
#print axioms SimApprox.SliceLower.dagger_bound
#check SimApprox.SliceLower.dagger_change
#print axioms SimApprox.SliceLower.dagger_change
#print SimApprox.leastSquaresSlices
#print axioms SimApprox.leastSquaresSlices
#check SimApprox.SliceRelations.least_squares
#print axioms SimApprox.SliceRelations.least_squares
#check SimApprox.reference_slices_moorePenrose
#print axioms SimApprox.reference_slices_moorePenrose

-- SimApprox/Products/CommutingExample.lean
#print SimApprox.CommutingExample.Letter
#print axioms SimApprox.CommutingExample.Letter
#print SimApprox.CommutingExample.Choice
#print axioms SimApprox.CommutingExample.Choice
#print SimApprox.CommutingExample.Pair
#print axioms SimApprox.CommutingExample.Pair
#print SimApprox.CommutingExample.W
#print axioms SimApprox.CommutingExample.W
#print SimApprox.CommutingExample.gen
#print axioms SimApprox.CommutingExample.gen
#print SimApprox.CommutingExample.direction
#print axioms SimApprox.CommutingExample.direction
#print SimApprox.CommutingExample.entry
#print axioms SimApprox.CommutingExample.entry
#check SimApprox.CommutingExample.gen_mul
#print axioms SimApprox.CommutingExample.gen_mul
#check SimApprox.CommutingExample.commuting
#print axioms SimApprox.CommutingExample.commuting
#check SimApprox.CommutingExample.entry_direction
#print axioms SimApprox.CommutingExample.entry_direction
#check SimApprox.CommutingExample.independent
#print axioms SimApprox.CommutingExample.independent
#print SimApprox.CommutingExample.chosenWord
#print axioms SimApprox.CommutingExample.chosenWord
#check SimApprox.CommutingExample.eval_chosen
#print axioms SimApprox.CommutingExample.eval_chosen
#check SimApprox.CommutingExample.span
#print axioms SimApprox.CommutingExample.span
#print SimApprox.CommutingExample.kernel
#print axioms SimApprox.CommutingExample.kernel
#print SimApprox.CommutingExample.selectRow
#print axioms SimApprox.CommutingExample.selectRow
#check SimApprox.CommutingExample.kernel_minor
#print axioms SimApprox.CommutingExample.kernel_minor
#check SimApprox.CommutingExample.kernel_rank
#print axioms SimApprox.CommutingExample.kernel_rank
#print SimApprox.CommutingExample.site
#print axioms SimApprox.CommutingExample.site
#print SimApprox.CommutingExample.block
#print axioms SimApprox.CommutingExample.block
#print SimApprox.CommutingExample.selectPair
#print axioms SimApprox.CommutingExample.selectPair
#check SimApprox.CommutingExample.read_direction
#print axioms SimApprox.CommutingExample.read_direction
#print SimApprox.CommutingExample.siteCut
#print axioms SimApprox.CommutingExample.siteCut
#check SimApprox.CommutingExample.siteCut_rank
#print axioms SimApprox.CommutingExample.siteCut_rank

-- SimApprox/Products/ScalePowers.lean
#check SimApprox.small_iff_isLittleO_rpow
#print axioms SimApprox.small_iff_isLittleO_rpow
#check SimApprox.uniformSmall_iff_isLittleO_rpow
#print axioms SimApprox.uniformSmall_iff_isLittleO_rpow

-- SimApprox/Core/SiteReadout.lean
#print SimApprox.siteBlock
#print axioms SimApprox.siteBlock
#check SimApprox.siteBlock_mem
#print axioms SimApprox.siteBlock_mem
#check SimApprox.contract_siteBlock_mem
#print axioms SimApprox.contract_siteBlock_mem
#check SimApprox.siteProduct_three
#print axioms SimApprox.siteProduct_three
#check SimApprox.hasWordReadout_of_spans
#print axioms SimApprox.hasWordReadout_of_spans
#check SimApprox.SpanGroups.map_sites
#print axioms SimApprox.SpanGroups.map_sites
#check SimApprox.span_halves
#print axioms SimApprox.span_halves
#check SimApprox.two_sided_site_readout
#print axioms SimApprox.two_sided_site_readout

-- SimApprox/Core/BlockReadout.lean
#print SimApprox.blockCoord
#print axioms SimApprox.blockCoord
#print SimApprox.blockSites
#print axioms SimApprox.blockSites
#check SimApprox.siteBlock_eq_block
#print axioms SimApprox.siteBlock_eq_block
#check SimApprox.siteProduct_eq_block
#print axioms SimApprox.siteProduct_eq_block
#check SimApprox.arrayNorm_siteBlock
#print axioms SimApprox.arrayNorm_siteBlock
#check SimApprox.arrayNorm_siteProduct
#print axioms SimApprox.arrayNorm_siteProduct
#check SimApprox.arrayNorm_siteBlock_sub
#print axioms SimApprox.arrayNorm_siteBlock_sub
#check SimApprox.arrayNorm_siteProduct_sub
#print axioms SimApprox.arrayNorm_siteProduct_sub
#print SimApprox.blockFunctional
#print axioms SimApprox.blockFunctional
#check SimApprox.blockFunctional_unit
#print axioms SimApprox.blockFunctional_unit
#check SimApprox.contract_siteBlock_eq_joint
#print axioms SimApprox.contract_siteBlock_eq_joint
#check SimApprox.siteBlock_contraction
#print axioms SimApprox.siteBlock_contraction

-- SimApprox/Core/SiteScale.lean
#print SimApprox.siteScale
#print axioms SimApprox.siteScale
#check SimApprox.siteScale_mem
#print axioms SimApprox.siteScale_mem
#check SimApprox.siteScale_mem_real
#print axioms SimApprox.siteScale_mem_real
#check SimApprox.siteScale_mul
#print axioms SimApprox.siteScale_mul
#check SimApprox.siteScale_bound
#print axioms SimApprox.siteScale_bound
#check SimApprox.uniform_matrixSqF
#print axioms SimApprox.uniform_matrixSqF
#check SimApprox.siteScale_moderate
#print axioms SimApprox.siteScale_moderate
#check SimApprox.siteScale_unit_moderate
#print axioms SimApprox.siteScale_unit_moderate

-- SimApprox/Core/PivotReadout.lean
#print SimApprox.SiteLabels
#print axioms SimApprox.SiteLabels
#print SimApprox.pivotCoeffs
#print axioms SimApprox.pivotCoeffs
#print SimApprox.pivotSlice
#print axioms SimApprox.pivotSlice
#check SimApprox.pivotSlice_base
#print axioms SimApprox.pivotSlice_base
#check SimApprox.SiteLetter.restrict
#print axioms SimApprox.SiteLetter.restrict
#check SimApprox.pivotSlice_error
#print axioms SimApprox.pivotSlice_error
#check SimApprox.corrected_pivots
#print axioms SimApprox.corrected_pivots
#check SimApprox.hasWordReadout_pivots
#print axioms SimApprox.hasWordReadout_pivots

-- SimApprox/Core/NormalizedReadout.lean
#print SimApprox.orderedSites
#print axioms SimApprox.orderedSites
#check SimApprox.baseBlock_eq_siteScale
#print axioms SimApprox.baseBlock_eq_siteScale
#check SimApprox.uniform_pivotCoeffs
#print axioms SimApprox.uniform_pivotCoeffs
#check SimApprox.normalized_readout_halves
#print axioms SimApprox.normalized_readout_halves

-- SimApprox/Core/JointReadout.lean
#check SimApprox.ordered_joint_readout
#print axioms SimApprox.ordered_joint_readout
#check SimApprox.normalized_joint_readout
#print axioms SimApprox.normalized_joint_readout

-- SimApprox/Core/Character.lean
#print SimApprox.jointEval
#print axioms SimApprox.jointEval
#check SimApprox.jointEval_X
#print axioms SimApprox.jointEval_X
#check SimApprox.jointEval_C
#print axioms SimApprox.jointEval_C
#check SimApprox.jointEval_mem
#print axioms SimApprox.jointEval_mem
#check SimApprox.jointEval_surjective
#print axioms SimApprox.jointEval_surjective
#check SimApprox.jointEval_lower
#print axioms SimApprox.jointEval_lower
#check SimApprox.jointEval_mixed
#print axioms SimApprox.jointEval_mixed
#check SimApprox.PrimaryDecomposition.polynomial_nilpotent
#print axioms SimApprox.PrimaryDecomposition.polynomial_nilpotent
#check SimApprox.PrimaryDecomposition.eval_eq_zero
#print axioms SimApprox.PrimaryDecomposition.eval_eq_zero
#check SimApprox.PrimaryDecomposition.eval_eq
#print axioms SimApprox.PrimaryDecomposition.eval_eq
#print SimApprox.jointCharacterValue
#print axioms SimApprox.jointCharacterValue
#check SimApprox.jointCharacterValue_eq
#print axioms SimApprox.jointCharacterValue_eq
#print SimApprox.PrimaryDecomposition.character
#print axioms SimApprox.PrimaryDecomposition.character
#check SimApprox.PrimaryDecomposition.character_eval
#print axioms SimApprox.PrimaryDecomposition.character_eval
#check SimApprox.PrimaryDecomposition.character_generator
#print axioms SimApprox.PrimaryDecomposition.character_generator
#check SimApprox.PrimaryDecomposition.character_nilpotent
#print axioms SimApprox.PrimaryDecomposition.character_nilpotent
#check SimApprox.PrimaryDecomposition.character_projected
#print axioms SimApprox.PrimaryDecomposition.character_projected
#check SimApprox.PrimaryDecomposition.character_projection
#print axioms SimApprox.PrimaryDecomposition.character_projection

-- SimApprox/Finish/Model.lean
#print SimApprox.tensorModel
#print axioms SimApprox.tensorModel
#check SimApprox.sqF_tensorModel
#print axioms SimApprox.sqF_tensorModel
#check SimApprox.sqF_tensorModel_le
#print axioms SimApprox.sqF_tensorModel_le
#check SimApprox.tensorModel_sub_C
#print axioms SimApprox.tensorModel_sub_C
#check SimApprox.tensorModel_sub_L
#print axioms SimApprox.tensorModel_sub_L
#check SimApprox.tensorModel_sub_A
#print axioms SimApprox.tensorModel_sub_A

-- SimApprox/Finish/Continuity.lean
#check SimApprox.Moderate.mul_small
#print axioms SimApprox.Moderate.mul_small
#check SimApprox.Small.square
#print axioms SimApprox.Small.square
#check SimApprox.small_sqF_trans
#print axioms SimApprox.small_sqF_trans
#check SimApprox.moderate_frob_perturb
#print axioms SimApprox.moderate_frob_perturb
#check SimApprox.moderate_frob_mul
#print axioms SimApprox.moderate_frob_mul
#check SimApprox.small_frob_mul_change
#print axioms SimApprox.small_frob_mul_change
#check SimApprox.small_tensorModel
#print axioms SimApprox.small_tensorModel
#check SimApprox.tensorModel_change
#print axioms SimApprox.tensorModel_change

-- SimApprox/Finish/Exact.lean
#check SimApprox.real_matrix_inverse
#print axioms SimApprox.real_matrix_inverse
#check SimApprox.tensorModel_real
#print axioms SimApprox.tensorModel_real
#check SimApprox.tensorModel_exact_rank
#print axioms SimApprox.tensorModel_exact_rank

-- SimApprox/Finish/Reconstruct.lean
#check SimApprox.reconstruct
#print axioms SimApprox.reconstruct

-- SimApprox/Finish/Axes.lean
#print SimApprox.extendAxes
#print axioms SimApprox.extendAxes
#check SimApprox.extendAxes_compl
#print axioms SimApprox.extendAxes_compl
#check SimApprox.extendAxes_frame
#print axioms SimApprox.extendAxes_frame
#check SimApprox.extendAxes_fixed
#print axioms SimApprox.extendAxes_fixed
#check SimApprox.extendAxes_active
#print axioms SimApprox.extendAxes_active
#check SimApprox.referenceRows_change
#print axioms SimApprox.referenceRows_change
#print SimApprox.SliceStage.changed
#print axioms SimApprox.SliceStage.changed
#check SimApprox.SliceStage.changed_rows
#print axioms SimApprox.SliceStage.changed_rows
#check SimApprox.SliceStage.changed_cutwise
#print axioms SimApprox.SliceStage.changed_cutwise
#check SimApprox.SliceStage.recover
#print axioms SimApprox.SliceStage.recover

-- SimApprox/Finish/Positions.lean
#print SimApprox.axisEmbedding
#print axioms SimApprox.axisEmbedding
#check SimApprox.disjoint_axis_map
#print axioms SimApprox.disjoint_axis_map
#print SimApprox.regularPosition
#print axioms SimApprox.regularPosition
#check SimApprox.axisEmbedding_regular
#print axioms SimApprox.axisEmbedding_regular
#check SimApprox.regularPosition_available
#print axioms SimApprox.regularPosition_available
#check SimApprox.split_remaining
#print axioms SimApprox.split_remaining
#check SimApprox.regular_disjoint
#print axioms SimApprox.regular_disjoint
#print SimApprox.remainingOrder
#print axioms SimApprox.remainingOrder
#check SimApprox.remainingOrder_restrict
#print axioms SimApprox.remainingOrder_restrict
#check SimApprox.remainingOrder_update
#print axioms SimApprox.remainingOrder_update

-- SimApprox/Finish/Scalars.lean
#print SimApprox.ScalarView
#print axioms SimApprox.ScalarView
#print SimApprox.ScalarView.realView
#print axioms SimApprox.ScalarView.realView
#print SimApprox.ScalarView.complexView
#print axioms SimApprox.ScalarView.complexView
#check SimApprox.ScalarView.conjugate
#print axioms SimApprox.ScalarView.conjugate
#check SimApprox.ScalarView.sq
#print axioms SimApprox.ScalarView.sq
#check SimApprox.ScalarView.sq_sub
#print axioms SimApprox.ScalarView.sq_sub
#check SimApprox.ScalarView.error
#print axioms SimApprox.ScalarView.error
#check SimApprox.ScalarView.rank
#print axioms SimApprox.ScalarView.rank
#check SimApprox.ScalarView.cutwise
#print axioms SimApprox.ScalarView.cutwise
#check SimApprox.ScalarView.descend
#print axioms SimApprox.ScalarView.descend
#check SimApprox.ScalarView.spanGroups
#print axioms SimApprox.ScalarView.spanGroups
#check SimApprox.ScalarView.comm_error
#print axioms SimApprox.ScalarView.comm_error

-- SimApprox/Finish/Generators.lean
#print SimApprox.SliceStage.excluded
#print axioms SimApprox.SliceStage.excluded
#print SimApprox.SliceStage.active
#print axioms SimApprox.SliceStage.active
#print SimApprox.SliceStage.support
#print axioms SimApprox.SliceStage.support
#print SimApprox.SliceStage.localMatrix
#print axioms SimApprox.SliceStage.localMatrix
#print SimApprox.SliceStage.rowsComplex
#print axioms SimApprox.SliceStage.rowsComplex
#print SimApprox.SliceStage.frameComplex
#print axioms SimApprox.SliceStage.frameComplex
#print SimApprox.SliceStage.label
#print axioms SimApprox.SliceStage.label
#check SimApprox.SliceStage.support_label
#print axioms SimApprox.SliceStage.support_label
#check SimApprox.SliceStage.label_available
#print axioms SimApprox.SliceStage.label_available
#check SimApprox.SliceStage.labels
#print axioms SimApprox.SliceStage.labels
#check SimApprox.SliceStage.spans
#print axioms SimApprox.SliceStage.spans
#check SimApprox.SliceStage.rowsComplex_norm
#print axioms SimApprox.SliceStage.rowsComplex_norm
#check SimApprox.SliceStage.frameComplex_norm
#print axioms SimApprox.SliceStage.frameComplex_norm
#check SimApprox.SliceStage.rowsComplex_fit
#print axioms SimApprox.SliceStage.rowsComplex_fit

-- SimApprox/Finish/Distance.lean
#check SimApprox.SliceStage.changed_apply
#print axioms SimApprox.SliceStage.changed_apply
#check SimApprox.SliceStage.model_error
#print axioms SimApprox.SliceStage.model_error

-- SimApprox/Finish/CorrectedSites.lean
#check SimApprox.Products.Sites.coreFactor_real
#print axioms SimApprox.Products.Sites.coreFactor_real
#print SimApprox.CoreTuple.withFactor
#print axioms SimApprox.CoreTuple.withFactor
#check SimApprox.CoreTuple.Valid.withFactor
#print axioms SimApprox.CoreTuple.Valid.withFactor
#print SimApprox.CoreTuple.Valid.normalizedLetter
#print axioms SimApprox.CoreTuple.Valid.normalizedLetter
#check SimApprox.CoreTuple.Valid.normalizedLetter_eq
#print axioms SimApprox.CoreTuple.Valid.normalizedLetter_eq
#check SimApprox.CoreTuple.Valid.factor_mem
#print axioms SimApprox.CoreTuple.Valid.factor_mem
#check SimApprox.CoreTuple.Valid.normalized_real
#print axioms SimApprox.CoreTuple.Valid.normalized_real
#check SimApprox.UniformModerate.subseq
#print axioms SimApprox.UniformModerate.subseq

-- SimApprox/Finish/Stage.lean
#print SimApprox.PivotStage
#print axioms SimApprox.PivotStage
#print SimApprox.PivotStage.P
#print axioms SimApprox.PivotStage.P
#print SimApprox.PivotStage.E
#print axioms SimApprox.PivotStage.E
#print SimApprox.PivotStage.G
#print axioms SimApprox.PivotStage.G
#print SimApprox.PivotStage.sizeG
#print axioms SimApprox.PivotStage.sizeG
#print SimApprox.PivotStage.order
#print axioms SimApprox.PivotStage.order
#print SimApprox.PivotStage.label
#print axioms SimApprox.PivotStage.label
#print SimApprox.PivotStage.coeff
#print axioms SimApprox.PivotStage.coeff
#print SimApprox.PivotStage.A
#print axioms SimApprox.PivotStage.A
#print SimApprox.PivotStage.raw
#print axioms SimApprox.PivotStage.raw
#print SimApprox.PivotStage.localCoeff
#print axioms SimApprox.PivotStage.localCoeff
#check SimApprox.PivotStage.disjoint
#print axioms SimApprox.PivotStage.disjoint
#check SimApprox.PivotStage.card
#print axioms SimApprox.PivotStage.card
#check SimApprox.PivotStage.full_spans
#print axioms SimApprox.PivotStage.full_spans
#check SimApprox.PivotStage.coeff_bound
#print axioms SimApprox.PivotStage.coeff_bound
#check SimApprox.PivotStage.letter_error
#print axioms SimApprox.PivotStage.letter_error
#print SimApprox.PivotStage.positions
#print axioms SimApprox.PivotStage.positions
#print SimApprox.PivotStage.rows
#print axioms SimApprox.PivotStage.rows
#print SimApprox.PivotStage.system
#print axioms SimApprox.PivotStage.system
#print SimApprox.PivotStage.tuple
#print axioms SimApprox.PivotStage.tuple
#check SimApprox.PivotStage.frame_norm
#print axioms SimApprox.PivotStage.frame_norm
#check SimApprox.PivotStage.tuple_valid
#print axioms SimApprox.PivotStage.tuple_valid

-- SimApprox/Finish/Fit.lean
#check SimApprox.model_cutwise
#print axioms SimApprox.model_cutwise
#check SimApprox.PivotStage.local_moderate
#print axioms SimApprox.PivotStage.local_moderate
#check SimApprox.PivotStage.active_moderate
#print axioms SimApprox.PivotStage.active_moderate
#check SimApprox.PivotStage.fitted_model
#print axioms SimApprox.PivotStage.fitted_model

-- SimApprox/Finish/RepairedProduct.lean
#check SimApprox.repaired_product
#print axioms SimApprox.repaired_product
#check SimApprox.reconstruct_after_repair
#print axioms SimApprox.reconstruct_after_repair

-- SimApprox/Finish/FinalRepair.lean
#check SimApprox.final_repair
#print axioms SimApprox.final_repair

-- SimApprox/Finish/Readout.lean
#check SimApprox.finish_readout
#print axioms SimApprox.finish_readout

-- SimApprox/Finish/Prepare.lean
#check SimApprox.prepare_commuting
#print axioms SimApprox.prepare_commuting
#check SimApprox.recover_model
#print axioms SimApprox.recover_model

-- SimApprox/Finish/Assemble.lean
#check SimApprox.assemble_model
#print axioms SimApprox.assemble_model
#check SimApprox.assemble_pivots
#print axioms SimApprox.assemble_pivots

-- SimApprox/Main.lean
#check SimApprox.reference_claim
#print axioms SimApprox.reference_claim
#check SimApprox.main_real_complex
#print axioms SimApprox.main_real_complex
#check SimApprox.main_metric
#print axioms SimApprox.main_metric
#check SimApprox.main_local
#print axioms SimApprox.main_local
#check SimApprox.main_tests
#print axioms SimApprox.main_tests

-- Public comparison target
#check SimApprox.simultaneous_approximation
#print axioms SimApprox.simultaneous_approximation

-- SimApprox/Algebra/JointSpaces.lean
#check SimApprox.PrimaryDecomposition.other_inverse
#print axioms SimApprox.PrimaryDecomposition.other_inverse
#check SimApprox.PrimaryDecomposition.mem_range_iff
#print axioms SimApprox.PrimaryDecomposition.mem_range_iff
#check SimApprox.PrimaryDecomposition.other_bijective
#print axioms SimApprox.PrimaryDecomposition.other_bijective
#check SimApprox.PrimaryDecomposition.range_eq_joint
#print axioms SimApprox.PrimaryDecomposition.range_eq_joint

-- SimApprox/Products/Operator.lean
#check SimApprox.idempotent_trace_rank
#print axioms SimApprox.idempotent_trace_rank
#check SimApprox.orthogonal_projection_difference
#print axioms SimApprox.orthogonal_projection_difference
#check SimApprox.idempotent_opNorm_ge_one
#print axioms SimApprox.idempotent_opNorm_ge_one
#check SimApprox.opNorm_le_sqrt_sqF
#print axioms SimApprox.opNorm_le_sqrt_sqF
#check SimApprox.sqF_mul_left_opNorm
#print axioms SimApprox.sqF_mul_left_opNorm
#check SimApprox.sqF_mul_right_opNorm
#print axioms SimApprox.sqF_mul_right_opNorm
#check SimApprox.slice_projection_error
#print axioms SimApprox.slice_projection_error
#check SimApprox.restore_component_sqF
#print axioms SimApprox.restore_component_sqF
#check SimApprox.SliceLower.vector_sq
#print axioms SimApprox.SliceLower.vector_sq
#check SimApprox.SliceLower.cancel_right
#print axioms SimApprox.SliceLower.cancel_right
#check SimApprox.SliceLower.dagger_opNorm
#print axioms SimApprox.SliceLower.dagger_opNorm

-- SimApprox/Supplement/Distinct.lean
#print SimApprox.DistinctTests
#print axioms SimApprox.DistinctTests
#print SimApprox.orientTest
#print axioms SimApprox.orientTest
#check SimApprox.mem_orientTest
#print axioms SimApprox.mem_orientTest
#check SimApprox.cutError_orientTest
#print axioms SimApprox.cutError_orientTest
#check SimApprox.distinct_test_list
#print axioms SimApprox.distinct_test_list
#check SimApprox.distinct_logarithmic_tests
#print axioms SimApprox.distinct_logarithmic_tests
#check SimApprox.distinct_joint_tests
#print axioms SimApprox.distinct_joint_tests

-- SimApprox/Products/SliceSpectra.lean
#check SimApprox.singularValue_of_gram_eq
#print axioms SimApprox.singularValue_of_gram_eq
#check SimApprox.gram_mul_frame_transpose
#print axioms SimApprox.gram_mul_frame_transpose
#print SimApprox.sliceStack
#print axioms SimApprox.sliceStack
#check SimApprox.sliceStack_gram
#print axioms SimApprox.sliceStack_gram
#check SimApprox.sliceStack_singularValue
#print axioms SimApprox.sliceStack_singularValue

-- SimApprox/Entropy/Complexification.lean
#check SimApprox.singularSq_complexify
#print axioms SimApprox.singularSq_complexify
#check SimApprox.singularValue_complexify
#print axioms SimApprox.singularValue_complexify
#check SimApprox.gramEntropy_complexify
#print axioms SimApprox.gramEntropy_complexify
#check SimApprox.cutError_complexify
#print axioms SimApprox.cutError_complexify
#check SimApprox.cutSpectrum_complexify
#print axioms SimApprox.cutSpectrum_complexify
#check SimApprox.spectralEntropy_complexify
#print axioms SimApprox.spectralEntropy_complexify

-- SimApprox/Main.lean
#check SimApprox.main_distinct_tests
#print axioms SimApprox.main_distinct_tests

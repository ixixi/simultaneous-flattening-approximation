module

import SimApprox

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

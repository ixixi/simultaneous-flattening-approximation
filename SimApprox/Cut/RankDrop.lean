module

public import SimApprox.Core.Readout

/-! # Removing a direction from a compressed flattening

Instead of selecting singular vectors, remove one unit vector in the row
space at a time. Right multiplication also transports the comparison
matrices, with a dimension-independent cost. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [RCLike K]

theorem unit_dot_star {u : J → K} (hu : ∑ j, ‖u j‖ ^ 2 = 1) :
    star u ⬝ᵥ u = 1 := by
  calc
    _ = ((∑ j, ‖u j‖ ^ 2 : ℝ) : K) := by
      rw [RCLike.ofReal_sum, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
    _ = _ := by simp [hu]

theorem matrixSqF_outer (v : I → K) (u : J → K) :
    matrixSqF (vecMulVec v (star u)) = (∑ i, ‖v i‖ ^ 2) * ∑ j, ‖u j‖ ^ 2 := by
  simp only [matrixSqF, vecMulVec_apply, norm_mul, Pi.star_apply, norm_star, mul_pow,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

variable [DecidableEq J]

/-- Projection off the line through u, acting on the column labels. -/
def dropLine (u : J → K) : Matrix J J K := 1 - vecMulVec u (star u)

/-- The image strictly shrinks because v detects a vector in the old image
and annihilates every vector of the new image. -/
theorem rank_dropLine (M : Matrix I J K) {u : J → K} (hu : ∑ j, ‖u j‖ ^ 2 = 1)
    (hv : ∃ v : I → K, u = M.conjTranspose.mulVec v) :
    (M * dropLine u).rank < M.rank := by
  obtain ⟨v,hv⟩ := hv
  have hs : star v ᵥ* M = star u := by rw [hv, mulVec_conjTranspose, star_star]
  have ha : star v ᵥ* (M * dropLine u) = 0 := by
    rw [← vecMul_vecMul, hs, dropLine, vecMul_sub, vecMul_one, vecMul_vecMulVec,
      unit_dot_star hu, one_smul, sub_self]
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge ?_ ?_
  · rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  intro h
  obtain ⟨w,hw⟩ := h (show M *ᵥ u ∈ LinearMap.range M.mulVecLin from ⟨u,rfl⟩)
  rw [mulVecLin_apply] at hw
  have bad := congrArg (fun x => star v ⬝ᵥ x) hw
  simp only [dotProduct_mulVec, ha, zero_dotProduct, hs, unit_dot_star hu] at bad
  exact zero_ne_one bad

theorem matrixSqF_dropLine_error (M : Matrix I J K) {u : J → K}
    (hu : ∑ j, ‖u j‖ ^ 2 = 1) :
    matrixSqF (M - M * dropLine u) = ∑ i, ‖M.mulVec u i‖ ^ 2 := by
  rw [dropLine, Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel, mul_vecMulVec,
    matrixSqF_outer, hu, mul_one]

theorem matrixSqF_dropLine_le (M : Matrix I J K) {u : J → K}
    (hu : ∑ j, ‖u j‖ ^ 2 = 1) : matrixSqF (M * dropLine u) ≤ 4 * matrixSqF M := by
  have h := matrixSqF_mul_le M (vecMulVec u (star u))
  rw [matrixSqF_outer, hu, one_mul, mul_one] at h
  rw [dropLine, Matrix.mul_sub, Matrix.mul_one]
  have he := matrixSqF_sub_le M 0 (M * vecMulVec u (star u))
  have hn (A : Matrix I J K) : matrixSqF (-A) = matrixSqF A := by
    simp [matrixSqF]
  rw [sub_zero, zero_sub, hn] at he
  linarith

end SimApprox
end
end

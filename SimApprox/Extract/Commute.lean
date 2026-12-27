module

public import SimApprox.Extract.SliceFit

/-! # Cancelling the reference double slice

A good contraction approximated by a product with a square right factor
gives a lower bound for the reference slice. This permits cancellation
when the two orders of slicing approximate the same matrix. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {I K : Type} [Fintype I] [RCLike K] {r : ℕ} {δ : ℝ}

/-- Transfer a lower bound from W to A via a square right factor D.
The cost is controlled by the squared Frobenius norm of D. -/
theorem matrixSqF_cancel_approx_right (A W : Matrix I (Fin r) K)
    (D B C : Matrix (Fin r) (Fin r) K) (hδ : 0 < δ)
    (hsmall : 4 * matrixSqF (W - A * D) ≤ δ)
    (hmin : ∀ v : Fin r → K, (∑ i, ‖v i‖ ^ 2) = 1 → δ ≤ ∑ i, ‖W.mulVec v i‖ ^ 2) :
    δ * matrixSqF (B - C) ≤ 4 * matrixSqF D * matrixSqF (A * (B - C)) := by
  have hlow := perturbed_slice_lower W (A * D) hsmall le_rfl hmin
  have hinj : Function.Injective D.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hv0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    have hpos : 0 < ∑ i, ‖v i‖ ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
    have he := hlow v
    rw [← Matrix.mulVec_mulVec, show D.mulVec v = 0 from hv, Matrix.mulVec_zero] at he
    exact (mul_pos hδ hpos).not_ge (by simpa using he)
  have hsurj := LinearMap.surjective_of_injective hinj
  rw [← matrixSqF_transpose (B - C), ← matrixSqF_transpose (A * (B - C))]
  unfold matrixSqF
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨v, hv⟩ := hsurj ((B - C).col j)
  rw [Matrix.mulVecLin_apply] at hv
  have hv' := mulVec_sq_le_matrixSqF D v
  rw [hv] at hv'
  have he := hlow v
  rw [← Matrix.mulVec_mulVec, hv] at he
  refine (mul_le_mul_of_nonneg_left hv' hδ.le).trans ?_
  rw [mul_left_comm, mul_assoc (4 : ℝ), mul_left_comm (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left he (matrixSqF_nonneg D)

private theorem two_slice_errors (A X Y : Matrix I (Fin r) K)
    (P Q : Matrix (Fin r) (Fin r) K) :
    matrixSqF (Y - A * (P * Q)) ≤
      2 * (matrixSqF (Y - X * Q) + matrixSqF (X - A * P) * matrixSqF Q) := by
  apply (matrixSqF_sub_le Y (X * Q) _).trans
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num)
  rw [← Matrix.mul_assoc, ← Matrix.sub_mul]
  exact matrixSqF_mul_le _ _

/-- Compare the two orders of applying P and Q. The intermediate
slices X and Z represent the respective first steps, Y the common
target, A the reference double slice and W the good contraction. -/
theorem matrixSqF_slice_commutator (A W X Z Y : Matrix I (Fin r) K)
    (D P Q : Matrix (Fin r) (Fin r) K) (hδ : 0 < δ)
    (hsmall : 4 * matrixSqF (W - A * D) ≤ δ)
    (hmin : ∀ v : Fin r → K, (∑ i, ‖v i‖ ^ 2) = 1 → δ ≤ ∑ i, ‖W.mulVec v i‖ ^ 2) :
    δ * matrixSqF (P * Q - Q * P) ≤ 16 * matrixSqF D *
      ((matrixSqF (Y - X * Q) + matrixSqF (X - A * P) * matrixSqF Q) +
       (matrixSqF (Y - Z * P) + matrixSqF (Z - A * Q) * matrixSqF P)) := by
  apply (matrixSqF_cancel_approx_right A W D (P * Q) (Q * P) hδ hsmall hmin).trans
  rw [Matrix.mul_sub]
  have h := matrixSqF_sub_le (A * (P * Q)) Y (A * (Q * P))
  rw [show matrixSqF (A * (P * Q) - Y) = matrixSqF (Y - A * (P * Q)) by
    rw [← neg_sub]; simp only [matrixSqF, Matrix.neg_apply, norm_neg]] at h
  have he := h.trans (mul_le_mul_of_nonneg_left (add_le_add
    (two_slice_errors A X Y P Q) (two_slice_errors A Z Y Q P)) (by norm_num))
  have hD := matrixSqF_nonneg D
  exact (mul_le_mul_of_nonneg_left he (show 0 ≤ 4 * matrixSqF D by positivity)).trans_eq
    (by ring)

end SimApprox
end
end

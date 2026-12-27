module

public import SimApprox.Cut.BlockStep
import Mathlib.Tactic.Linarith

/-! # Fitting two slices in a common column space

A lower bound on the reference slice survives the error of the first
approximation. Its approximating columns then span the entire common
space, so we can solve for the other slice column by column. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {I K : Type} [Fintype I] [RCLike K] {r : ℕ} {δ η : ℝ}

private theorem scale_slice_vector (v : Fin r → K) (hv : v ≠ 0) :
    ∃ a : K, ∑ i, ‖(a • v) i‖ ^ 2 = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have h : 0 < ∑ i, ‖v i‖ ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  refine ⟨(RCLike.ofReal (Real.sqrt (∑ i, ‖v i‖ ^ 2)))⁻¹, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, norm_inv,
    RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt h.le,
    inv_mul_cancel₀ h.ne']

/-- A perturbation consuming at most one quarter of the squared lower
bound preserves one quarter of that bound on every vector. -/
theorem perturbed_slice_lower (X A : Matrix I (Fin r) K)
    (hsmall : 4 * η ≤ δ) (hX : matrixSqF (X - A) ≤ η)
    (hmin : ∀ v : Fin r → K, (∑ i, ‖v i‖ ^ 2) = 1 → δ ≤ ∑ i, ‖X.mulVec v i‖ ^ 2)
    (v : Fin r → K) :
    δ * (∑ i, ‖v i‖ ^ 2) ≤ 4 * ∑ i, ‖A.mulVec v i‖ ^ 2 := by
  have hu (w : Fin r → K) (hw : (∑ i, ‖w i‖ ^ 2) = 1) :
      δ ≤ 4 * ∑ i, ‖A.mulVec w i‖ ^ 2 := by
    have he := mulVec_sq_le_matrixSqF (X - A) w
    rw [hw, mul_one, Matrix.sub_mulVec] at he
    have htri : ∑ i, ‖X.mulVec w i‖ ^ 2 ≤
        2 * ((∑ i, ‖(X.mulVec w - A.mulVec w) i‖ ^ 2) + ∑ i, ‖A.mulVec w i‖ ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : ‖X.mulVec w i‖ ≤ ‖(X.mulVec w - A.mulVec w) i‖ + ‖A.mulVec w i‖ := by
        simpa only [Pi.sub_apply, sub_add_cancel] using
          norm_add_le ((X.mulVec w - A.mulVec w) i) (A.mulVec w i)
      exact (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans add_sq_le
    linarith only [he.trans hX, hsmall, hmin w hw, htri]
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨a, hunit⟩ := scale_slice_vector v hv
  have ha : a ≠ 0 := by intro ha; simp [ha] at hunit
  have he := hu _ hunit
  simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    ← Finset.mul_sum] at he hunit
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr ha))
  rw [mul_left_comm, hunit, mul_one, mul_left_comm _ (4 : ℝ)]
  exact he

/-- Fit a second slice by a matrix acting on the right of a reference
slice. The same matrix fits their common-space approximations exactly.
All errors and singular-value bounds are squared. -/
theorem exists_slice_fit (X Y A B : Matrix I (Fin r) K) (W : Submodule K (I → K))
    (hδ : 0 < δ) (_hη : 0 ≤ η) (hsmall : 4 * η ≤ δ)
    (hX : matrixSqF (X - A) ≤ η) (hY : matrixSqF (Y - B) ≤ η)
    (hmin : ∀ v : Fin r → K, (∑ i, ‖v i‖ ^ 2) = 1 → δ ≤ ∑ i, ‖X.mulVec v i‖ ^ 2)
    (ha : ∀ j, A.col j ∈ W) (hb : ∀ j, B.col j ∈ W) (hw : Module.finrank K W ≤ r) :
    ∃ M : Matrix (Fin r) (Fin r) K, A * M = B ∧ δ * matrixSqF M ≤ 4 * matrixSqF B ∧
        matrixSqF (Y - X * M) ≤ 2 * (η + η * matrixSqF M) := by
  have hlow := perturbed_slice_lower X A hsmall hX hmin
  have hinj : Function.Injective A.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hv0
    obtain ⟨a, hunit⟩ := scale_slice_vector v hv0
    have he := hlow (a • v)
    rw [hunit, Matrix.mulVec_smul, show A.mulVec v = 0 from hv] at he
    exact hδ.not_ge (by simpa using he)
  have hsub : A.mulVecLin.range ≤ W := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ha j
  have heq : A.mulVecLin.range = W := by
    apply Submodule.eq_of_le_of_finrank_le hsub
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
    exact hw
  have hsol (j : Fin r) : ∃ v, A.mulVec v = B.col j := by
    have h : B.col j ∈ A.mulVecLin.range := heq.symm ▸ hb j
    exact h
  choose v hv using hsol
  let M : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => v j i
  have hM : A * M = B := Matrix.ext fun i j => congrFun (hv j) i
  refine ⟨M, hM, ?_, ?_⟩
  · rw [← matrixSqF_transpose M, ← matrixSqF_transpose B]
    unfold matrixSqF
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := hlow (v j)
    rw [hv j] at h
    exact h
  apply (matrixSqF_sub_le Y B (X * M)).trans
  refine mul_le_mul_of_nonneg_left (add_le_add hY ?_) (by positivity)
  have hd : B - X * M = -((X - A) * M) := by rw [Matrix.sub_mul, hM, neg_sub]
  rw [hd, show matrixSqF (-((X - A) * M)) = matrixSqF ((X - A) * M) by simp [matrixSqF]]
  exact (matrixSqF_mul_le _ _).trans (mul_le_mul_of_nonneg_right hX (matrixSqF_nonneg _))

end SimApprox
end
end

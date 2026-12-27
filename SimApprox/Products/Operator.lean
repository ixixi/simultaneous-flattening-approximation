module

public import SimApprox.Products.MoorePenrose
public import SimApprox.Products.Frobenius
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Trace

/-! # Operator norms and projection identities used in the slice estimates -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix
open scoped Matrix.Norms.L2Operator

variable {I J L F : Type} [RCLike F] [Fintype I] [Fintype J] [Fintype L]
    {r : ℕ} {δ : ℝ}

private theorem sqF_trace (A : Matrix I J F) : (matrixSqF A : F) = (Aᴴ * A).trace := by
  rw [matrixSqF, Finset.sum_comm, Matrix.trace]
  simp only [RCLike.ofReal_sum, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, RCLike.ofReal_pow]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    (RCLike.mul_conj (A i j)).symm.trans (mul_comm _ _)

theorem idempotent_trace_rank {P : Matrix I I F} (hp : P * P = P) :
    P.trace = (P.rank : F) := by
  have h : IsIdempotentElem P.mulVecLin := by
    show P.mulVecLin * P.mulVecLin = P.mulVecLin
    ext x i
    change (P *ᵥ P *ᵥ x) i = (P *ᵥ x) i
    rw [Matrix.mulVec_mulVec,hp]
  rw [← Matrix.trace_mulVecLin_eq,((LinearMap.isProj_range_iff_isIdempotentElem _).mpr h).trace,Matrix.finrank_range_mulVecLin]

/-- For equal-rank orthogonal projections, the energy of the difference
is twice the energy discarded from the second range by the first. -/
theorem orthogonal_projection_difference [DecidableEq I] {P Q : Matrix I I F}
    (hp : P * P = P) (hq : Q * Q = Q) (hps : Pᴴ = P) (hqs : Qᴴ = Q)
    (hr : P.rank = Q.rank) :
    matrixSqF (P-Q) = 2 * matrixSqF ((1-P)*Q) := by
  have he : ((1-P)*Q)ᴴ * ((1-P)*Q) = Q - Q * P * Q := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hps,hqs,
      ← Matrix.mul_assoc,Matrix.mul_assoc Q,show (1-P)*(1-P) = 1-P by
        rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hp,sub_self,sub_zero],
      Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hq]
  apply RCLike.ofReal_injective (K := F)
  rw [RCLike.ofReal_mul,RCLike.ofReal_ofNat,sqF_trace,sqF_trace,he,Matrix.trace_sub,
    Matrix.trace_mul_cycle Q P Q,hq,Matrix.conjTranspose_sub,hps,hqs,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_sub,hp,hq,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_mul_comm P Q,idempotent_trace_rank hp,idempotent_trace_rank hq,hr]
  ring

/-- The projection need not be orthogonal. -/
theorem idempotent_opNorm_ge_one [DecidableEq I] {P : Matrix I I F} (hp : P * P = P)
    (hne : P ≠ 0) : 1 ≤ ‖P‖ := by
  have h := Matrix.l2_opNorm_mul P P
  rw [hp] at h
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hne)).mp (by simpa using h)

theorem opNorm_le_sqrt_sqF [DecidableEq J] (A : Matrix I J F) :
    ‖A‖ ≤ √(matrixSqF A) := by
  apply (Matrix.l2_opNorm_le_frobenius_norm A).trans
  rw [Matrix.frobenius_norm_def,Real.sqrt_eq_rpow]
  simp [matrixSqF,one_div]

theorem sqF_mul_left_opNorm [DecidableEq J] (A : Matrix I J F) (B : Matrix J L F) :
    matrixSqF (A * B) ≤ ‖A‖ ^ 2 * matrixSqF B := by
  rw [← matrixSqF_transpose,← matrixSqF_transpose B]
  unfold matrixSqF
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  have h := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A (B.col l)) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
  exact h

private theorem sqF_adjoint (A : Matrix I J F) : matrixSqF Aᴴ = matrixSqF A := by
  rw [← matrixSqF_transpose A]
  simp only [matrixSqF,Matrix.conjTranspose_apply,Matrix.transpose_apply,norm_star]

theorem sqF_mul_right_opNorm [DecidableEq J] [DecidableEq L]
    (A : Matrix I J F) (B : Matrix J L F) :
    matrixSqF (A * B) ≤ matrixSqF A * ‖B‖ ^ 2 := by
  rw [← sqF_adjoint,Matrix.conjTranspose_mul,mul_comm]
  simpa only [Matrix.l2_opNorm_conjTranspose,sqF_adjoint] using sqF_mul_left_opNorm Bᴴ Aᴴ

/-- The leading slice projection is controlled by the raw slice error and
the operator norm of its Moore–Penrose inverse. -/
theorem slice_projection_error [DecidableEq I] (P : Matrix I I F) (X : Matrix I (Fin r) F) :
    ‖(1-P) * (X * sliceDagger X)‖ ≤ √(matrixSqF ((1-P)*X)) * ‖sliceDagger X‖ := by
  rw [← Matrix.mul_assoc]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
    (opNorm_le_sqrt_sqF _) (norm_nonneg _))

/-- The restoration inequality in the simultaneous projection argument
holds with no factors depending on either label space. -/
theorem restore_component_sqF {A B : Type} [Fintype A] [Fintype B]
    (V : B → Matrix I (Fin r) F) (U : A → Matrix (Fin r) (Fin r) F)
    (P : Matrix (Fin r) (Fin r) F) :
    ∑ b, ∑ a, matrixSqF (V b * U a * P) ≤
      (∑ b, matrixSqF (V b)) * (∑ a, matrixSqF (U a)) * ‖P‖ ^ 2 := by
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro b _
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  exact (sqF_mul_right_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (matrixSqF_mul_le _ _) (sq_nonneg _))

/-- Homogeneous form of the squared least-singular-value inequality. -/
theorem SliceLower.vector_sq {X : Matrix I (Fin r) F} (hx : SliceLower X δ)
    (v : Fin r → F) :
    δ * ∑ i, ‖v i‖ ^ 2 ≤ ∑ j, ‖(X *ᵥ v) j‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  let u := ∑ i, ‖v i‖ ^ 2
  have hu : 0 < u := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  let z : F := (RCLike.ofReal (√u))⁻¹
  have hz : ‖z‖ ^ 2 * u = 1 := by
    rw [show ‖z‖ = (√u)⁻¹ by simp [z,abs_of_nonneg (Real.sqrt_nonneg _)],
      inv_pow,Real.sq_sqrt hu.le,inv_mul_cancel₀ hu.ne']
  have h := hx (z • v) (by
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum]
    exact hz)
  simp only [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,
    ← Finset.mul_sum] at h
  have hp : 0 < ‖z‖ ^ 2 := (sq_nonneg _).lt_of_ne fun he => by
    rw [← he,zero_mul] at hz
    exact zero_ne_one hz
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm,show ‖z‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 = 1 from hz,mul_one]
  exact h

/-- A lower bound on AD forces a lower bound on A divided by the
operator norm of the square right factor D. -/
theorem SliceLower.cancel_right {A : Matrix I (Fin r) F} {D : Matrix (Fin r) (Fin r) F}
    (h : SliceLower (A * D) δ) (hδ : 0 < δ) (x : Fin r → F) :
    δ * ∑ i, ‖x i‖ ^ 2 ≤ ‖D‖ ^ 2 * ∑ j, ‖(A *ᵥ x) j‖ ^ 2 := by
  have hd : Function.Injective D.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hp : 0 < ∑ i, ‖v i‖ ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
    have he := h.vector_sq v
    rw [← Matrix.mulVec_mulVec,show D *ᵥ v = 0 from hv,Matrix.mulVec_zero] at he
    exact (mul_pos hδ hp).not_ge (by simpa using he)
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hd x
  rw [Matrix.mulVecLin_apply] at hv
  have he := h.vector_sq v
  rw [← Matrix.mulVec_mulVec,hv] at he
  have hx := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec D v) 2
  rw [hv,mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at hx
  refine (mul_le_mul_of_nonneg_left hx hδ.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

theorem SliceLower.dagger_opNorm [DecidableEq I] {X : Matrix I (Fin r) F}
    (h : SliceLower X δ) (hδ : 0 < δ) : ‖sliceDagger X‖ ≤ (√δ)⁻¹ := by
  have hp : IsStarProjection (X * sliceDagger X) :=
    ⟨h.dagger_idem hδ, sliceDagger_hermitian X⟩
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖WithLp.toLp 2 (sliceDagger X *ᵥ v.ofLp)‖ ≤ _
  rw [← mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hδ),← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hδ).ne',one_mul]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt hδ.le,EuclideanSpace.norm_sq_eq]
  apply (h.vector_sq _).trans
  rw [Matrix.mulVec_mulVec]
  have hb := (Matrix.l2_opNorm_mulVec _ v.ofLp).trans
    (mul_le_of_le_one_left (norm_nonneg _) hp.norm_le)
  rw [WithLp.toLp_ofLp] at hb
  have hk := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [EuclideanSpace.norm_sq_eq] at hk
  exact hk

end SimApprox
end
end

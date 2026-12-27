module

public import SimApprox.Cut.Isometry
public import SimApprox.Extract.SliceFit

/-! # Reading a family of slices from one low-rank approximation

The columns of each block of a flattening are encoded using the same
frame. Applying the adjoint to a transposed block decodes its slice
without increasing the squared error. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [RCLike K] {r n : ℕ} {δ η : ℝ}

/-- Decode one approximant for the whole flattening into approximants
for the individual slices, all with columns in its column space. -/
theorem exists_common_slice_space (L : Matrix J (Fin r) K)
    (U : Fin n → Matrix I (Fin r) K) (T A : Matrix I (Fin n × J) K)
    (hL : Lᴴ * L = 1) (hT : ∀ i a j, T i (a, j) = (U a * Lᵀ) i j)
    (hr : A.rank ≤ r) (he : matrixSqF (T - A) ≤ η) :
    ∃ (W : Submodule K (I → K)) (B : Fin n → Matrix I (Fin r) K),
      Module.finrank K W ≤ r ∧
      ∀ a, (∀ j, (B a).col j ∈ W) ∧ matrixSqF (U a - B a) ≤ η := by
  classical
  let W := A.mulVecLin.range
  let V (a : Fin n) := A.submatrix id (Prod.mk a)
  let B (a : Fin n) := (Lᴴ * (V a)ᵀ)ᵀ
  refine ⟨W, B, A.finrank_range_mulVecLin.trans_le hr, ?_⟩
  intro a
  constructor
  · intro k
    have hcol : (B a).col k = ∑ j, Lᴴ k j • A.col (a, j) := by
      ext i
      simp only [B, V, Matrix.col_apply, Matrix.transpose_apply, Matrix.mul_apply,
        Matrix.submatrix_apply, id_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hcol]
    exact W.sum_mem fun j _ => W.smul_mem _ ⟨Pi.single (a, j) 1, A.mulVec_single_one _⟩
  have hblock : matrixSqF (U a * Lᵀ - V a) ≤ matrixSqF (T - A) := by
    simp only [V, matrixSqF, Matrix.sub_apply, Matrix.submatrix_apply, id_eq,
      Fintype.sum_prod_type, hT]
    refine Finset.sum_le_sum fun i _ => ?_
    apply Finset.single_le_sum _ (Finset.mem_univ a)
    exact fun b _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hdecode : Lᴴ * (U a * Lᵀ - V a)ᵀ = (U a - B a)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_sub, ← Matrix.mul_assoc, hL, Matrix.one_mul, Matrix.transpose_sub]
    simp only [B, Matrix.transpose_transpose]
  have hbound := matrixSqF_adjoint_frame L hL (U a * Lᵀ - V a)ᵀ
  rw [hdecode, matrixSqF_transpose, matrixSqF_transpose] at hbound
  exact hbound.trans (hblock.trans he)

/-- A well-conditioned reference slice determines a simultaneous family
of right multipliers. Its own multiplier equals the identity. -/
theorem exists_slice_family_fit (L : Matrix J (Fin r) K)
    (U : Fin n → Matrix I (Fin r) K) (T A : Matrix I (Fin n × J) K)
    (hL : Lᴴ * L = 1) (hT : ∀ i a j, T i (a, j) = (U a * Lᵀ) i j)
    (hr : A.rank ≤ r) (he : matrixSqF (T - A) ≤ η)
    (a₀ : Fin n) (hδ : 0 < δ) (hsmall : 4 * η ≤ δ)
    (hmin : ∀ v : Fin r → K, (∑ i, ‖v i‖ ^ 2) = 1 → δ ≤ ∑ i, ‖(U a₀).mulVec v i‖ ^ 2) :
    ∃ M : Fin n → Matrix (Fin r) (Fin r) K, M a₀ = 1 ∧
      ∀ a, δ * matrixSqF (M a) ≤ 8 * (matrixSqF (U a) + η) ∧
        matrixSqF (U a - U a₀ * M a) ≤ 2 * (η + η * matrixSqF (M a)) := by
  obtain ⟨W, B, hw, hb⟩ := exists_common_slice_space L U T A hL hT hr he
  have hη := (matrixSqF_nonneg _).trans he
  choose M hM hnorm herr using fun a =>
    exists_slice_fit (U a₀) (U a) (B a₀) (B a) W hδ hη hsmall (hb a₀).2 (hb a).2
      hmin (hb a₀).1 (hb a).1 hw
  refine ⟨M, ?_, fun a => ⟨?_, herr a⟩⟩
  · apply Matrix.col_injective
    funext j
    apply sub_eq_zero.mp
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hpos : 0 < ∑ i, ‖((M a₀).col j - (1 : Matrix (Fin r) (Fin r) K).col j) i‖ ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨i, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
    have hlow := perturbed_slice_lower (U a₀) (B a₀) hsmall (hb a₀).2 hmin
      ((M a₀).col j - (1 : Matrix (Fin r) (Fin r) K).col j)
    rw [Matrix.mulVec_sub] at hlow
    have hcol : (B a₀).mulVec ((M a₀).col j) =
        (B a₀).mulVec ((1 : Matrix (Fin r) (Fin r) K).col j) :=
      congrArg (fun Z => Matrix.col Z j) ((hM a₀).trans (Matrix.mul_one _).symm)
    rw [hcol, sub_self] at hlow
    exact (mul_pos hδ hpos).not_ge (by simpa using hlow)
  have h := matrixSqF_sub_le (B a) (U a) 0
  rw [sub_zero, sub_zero, show matrixSqF (B a - U a) = matrixSqF (U a - B a) by
      rw [← neg_sub]; simp only [matrixSqF, Matrix.neg_apply, norm_neg]] at h
  linarith only [h, (hb a).2, hnorm a]

end SimApprox
end
end

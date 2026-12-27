module

public import SimApprox.Cut.Isometry
public import SimApprox.Cut.RankDrop

/-! # Factorization at a reference cut

A positive squared distance from all lower ranks gives a uniform
squared lower bound on the right factor. The factorization uses
ordinary transpose, including over the complex numbers. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {I J K : Type} [RCLike K] [Fintype I] [Fintype J] {r : ℕ} {δ : ℝ}

/-- The gap forces the decoder to have r columns. Removing one unit
direction from the coefficient matrix yields a lower-rank competitor. -/
theorem exists_gap_factor (Z : Matrix I J K) (hr : 0 < r) (hz : Z.rank ≤ r) (hδ : 0 < δ)
    (hgap : ∀ A : Matrix I J K, A.rank ≤ r - 1 → δ ≤ matrixSqF (Z - A)) :
    ∃ (L : Matrix I (Fin r) K) (U : Matrix J (Fin r) K),
      Lᴴ * L = 1 ∧ Z = L * Uᵀ ∧ matrixSqF U = matrixSqF Z ∧
      ∀ v : Fin r → K, (∑ i, ‖v i‖ ^ 2) = 1 → δ ≤ ∑ j, ‖U.mulVec v j‖ ^ 2 := by
  obtain ⟨s,L,hs,hL,hfix⟩ := exists_column_frame Z
  have hZ : r ≤ Z.rank := by
    by_contra! hlt
    have h := hgap Z (by omega)
    simp [matrixSqF] at h
    exact hδ.not_ge h
  have hLZ := Matrix.rank_mul_le_left (L * Lᴴ) Z
  rw [hfix] at hLZ
  have hwidth : (L * Lᴴ).rank ≤ s :=
    (Matrix.rank_mul_le_left _ _).trans (L.rank_le_card_width.trans_eq (Fintype.card_fin _))
  have he : s = r := by omega
  subst s
  let U := (Lᴴ * Z)ᵀ
  have hf : Z = L * Uᵀ := by
    rw [Matrix.mul_assoc] at hfix
    simpa only [U,transpose_transpose] using hfix.symm
  refine ⟨L,U,hL,hf,?_,?_⟩
  · exact (matrixSqF_transpose U).symm.trans ((matrixSqF_frame L hL _).symm.trans
      (congrArg matrixSqF hf.symm))
  intro v hv
  have hd : (dropLine v).rank < r := by
    have h := rank_dropLine (1 : Matrix (Fin r) (Fin r) K) hv ⟨v, by simp⟩
    simpa only [one_mul,rank_one,Fintype.card_fin] using h
  have hlow : (L * (U * dropLine v)ᵀ).rank ≤ r - 1 := by
    apply (Matrix.rank_mul_le_right _ _).trans
    rw [Matrix.rank_transpose]
    exact (Matrix.rank_mul_le_right _ _).trans (by omega)
  have h := hgap _ hlow
  rw [hf, ← Matrix.mul_sub, matrixSqF_frame L hL, ← Matrix.transpose_sub,
    matrixSqF_transpose, matrixSqF_dropLine_error U hv] at h
  exact h

end SimApprox
end
end

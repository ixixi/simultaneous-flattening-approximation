module

public import SimApprox.Singular.Basis
public import SimApprox.Singular.Tail

/-! # Best rank-k approximation in Frobenius norm -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {I J F : Type} [RCLike F]

/-- The minimum is attained by truncation in a sorted eigenbasis. The
index set of the tail is empty when k is at least the row dimension. -/
theorem best_approximation [Fintype I] [Fintype J] [DecidableEq I]
    (M : Matrix I J F) (k : ℕ) :
    IsLeast {z : ℝ | ∃ A : Matrix I J F, A.rank ≤ k ∧ matrixSqF (M-A) = z}
      (∑ i : Fin (Fintype.card I) with k ≤ i.val, singularValue M i.val ^ 2) := by
  simp_rw [singularValue_sq]
  obtain ⟨Q,hQ,hQ',hM⟩ := singular_basis M
  constructor
  · obtain ⟨B,hB,he⟩ := diagonal_tail_witness k (Qᴴ * M) hM
    refine ⟨Q * B, (Matrix.rank_mul_le_right _ _).trans hB, ?_⟩
    rw [← he, ← matrixSqF_frame Q hQ, Matrix.mul_sub, ← Matrix.mul_assoc, hQ', Matrix.one_mul]
  rintro z ⟨A,hA,rfl⟩
  have h := diagonal_tail_le (Qᴴ * M) hM (singularSq_antitone M)
    (Qᴴ * A) ((Matrix.rank_mul_le_right _ _).trans hA)
  have he : (Qᴴ)ᴴ * Qᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose, hQ']
  rwa [← Matrix.mul_sub, matrixSqF_frame _ he] at h

theorem cutError_singular_tail {d : ℕ} {m : Fin d → ℕ}
    (X : Arr F m) (S : Finset (Fin d)) (k : ℕ) :
    cutError k X S =
      Real.sqrt (∑ i : Fin (Fintype.card (Coord m S)) with k ≤ i.val,
        singularValue (flat S X) i.val ^ 2) := by
  rw [← (cutError_minimum k X S).unique (best_approximation (flat S X) k),
    Real.sqrt_sq (cutError_nonneg k X S)]

end SimApprox
end
end

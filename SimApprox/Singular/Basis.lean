module

public import SimApprox.Distance
public import Mathlib.Analysis.Matrix.PosDef

/-! # Singular values from the left Gram matrix -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {I J F : Type} [Fintype I] [Fintype J] [RCLike F] [DecidableEq I]

/-- Eigenvalues of the left Gram matrix, in decreasing order with multiplicity. -/
def singularSq (A : Matrix I J F) : Fin (Fintype.card I) → ℝ :=
  (isHermitian_mul_conjTranspose_self A).eigenvalues₀

theorem singularSq_antitone (A : Matrix I J F) : Antitone (singularSq A) :=
  (isHermitian_mul_conjTranspose_self A).eigenvalues₀_antitone

private def rowOrder (I : Type) [Fintype I] : Fin (Fintype.card I) ≃ I :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

private theorem ordered_eigenvalue (A : Matrix I J F) (i : Fin (Fintype.card I)) :
    (isHermitian_mul_conjTranspose_self A).eigenvalues (rowOrder I i) = singularSq A i := by
  unfold IsHermitian.eigenvalues
  change singularSq A ((rowOrder I).symm (rowOrder I i)) = _
  rw [Equiv.symm_apply_apply]

theorem singularSq_nonneg (A : Matrix I J F) (i : Fin (Fintype.card I)) :
    0 ≤ singularSq A i := by
  rw [← ordered_eigenvalue]
  exact eigenvalues_self_mul_conjTranspose_nonneg _ _

/-- Zero-based numbering, with zeros beyond the left dimension. -/
def singularValue (A : Matrix I J F) (i : ℕ) : ℝ :=
  if h : i < Fintype.card I then Real.sqrt (singularSq A ⟨i,h⟩) else 0

theorem singularValue_sq (A : Matrix I J F) (i : Fin (Fintype.card I)) :
    singularValue A i.val ^ 2 = singularSq A i := by
  rw [singularValue, dite_eq_left i.isLt, Real.sq_sqrt (singularSq_nonneg _ _)]

theorem singularValue_antitone (A : Matrix I J F) : Antitone (singularValue A) := by
  intro i j hij
  unfold singularValue
  split_ifs with hi hj
  · exact Real.sqrt_le_sqrt (singularSq_antitone A (show (⟨i,_⟩ : Fin _) ≤ ⟨j,_⟩ from hij))
  · omega
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- Sort the eigenbasis and expose the diagonal matrix of squared row norms. -/
theorem singular_basis (A : Matrix I J F) :
    ∃ Q : Matrix I (Fin (Fintype.card I)) F, Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧
      Qᴴ * A * (Qᴴ * A)ᴴ = diagonal (fun i => (singularSq A i : F)) := by
  let h := isHermitian_mul_conjTranspose_self A
  let V : Matrix I I F := h.eigenvectorUnitary
  let e := rowOrder I
  let Q := V.submatrix (Equiv.refl I) e
  have hV : Vᴴ * V = 1 := h.eigenvectorUnitary.prop.1
  have hV' : V * Vᴴ = 1 := h.eigenvectorUnitary.prop.2
  have hv : Vᴴ * (A * Aᴴ) * V = diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
    have hd := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hd
    exact hd
  refine ⟨Q,?_,?_,?_⟩
  · unfold Q
    rw [conjTranspose_submatrix, submatrix_mul_equiv, hV, submatrix_one_equiv]
  · unfold Q
    rw [conjTranspose_submatrix, submatrix_mul_equiv, hV', submatrix_one_equiv]
  rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc Qᴴ A]
  change Qᴴ * (A * Aᴴ).submatrix (Equiv.refl I) (Equiv.refl I) * Q = _
  unfold Q
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, hv]
  ext i j
  simp only [submatrix_apply, Matrix.diagonal_apply, Equiv.apply_eq_iff_eq, Function.comp_apply]
  rw [show h.eigenvalues (e i) = singularSq A i from ordered_eigenvalue A i]

/-- Truncate a matrix with orthogonal rows to the first k rows. -/
theorem diagonal_tail_witness {d : ℕ} (k : ℕ) (M : Matrix (Fin d) J F)
    {w : Fin d → ℝ} (hM : M * Mᴴ = diagonal (fun i => (w i : F))) :
    ∃ B : Matrix (Fin d) J F, B.rank ≤ k ∧
      matrixSqF (M-B) = ∑ i : Fin d with k ≤ i.val, w i := by
  let S := Finset.univ.filter fun i : Fin d => i.val < k
  let B : Matrix (Fin d) J F := Matrix.of fun i j => if i.val < k then M i j else 0
  refine ⟨B,?_,?_⟩
  · have hc : S.card ≤ k := by
      rw [← Finset.card_range k]
      apply Finset.card_le_card_of_injOn Fin.val
      · exact fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      exact Fin.val_injective.injOn
    apply (Matrix.rank_le_card_of_support_subset B S ?_).trans hc
    rw [Function.support_subset_iff']
    intro i hi
    ext j
    change i ∉ S at hi
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hi
    simp [B,hi,Matrix.row]
  rw [matrixSqF,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < k
  · simp [B,hi,not_le.mpr hi]
  simp only [Matrix.sub_apply,B,Matrix.of_apply,ite_eq_right hi,sub_zero,ite_eq_left (le_of_not_gt hi)]
  apply RCLike.ofReal_injective (K := F)
  have h := congrArg (fun A => A i i) hM
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,diagonal_apply_eq,RCLike.star_def,
    RCLike.mul_conj,RCLike.ofReal_sum,RCLike.ofReal_pow] using h

end SimApprox
end
end

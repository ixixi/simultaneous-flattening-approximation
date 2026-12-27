module

public import SimApprox.Singular.Best

/-! # Capping a flattening at its first discarded singular value -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {I J F : Type} [Fintype I] [Fintype J] [RCLike F] [DecidableEq I]

omit [Fintype I] in
theorem diagonal_row_energy (A : Matrix I J F) {w : I → ℝ}
    (h : A * Aᴴ = diagonal (fun i => (w i : F))) (i : I) :
    ∑ j, ‖A i j‖ ^ 2 = w i := by
  apply RCLike.ofReal_injective (K := F)
  have he := congrArg (fun M => M i i) h
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,diagonal_apply_eq,RCLike.star_def,
    RCLike.mul_conj,RCLike.ofReal_sum,RCLike.ofReal_pow] using he

private theorem star_energy {L : Type} [Fintype L] (x : L → F) :
    ((∑ i, ‖x i‖ ^ 2 : ℝ) : F) = star x ⬝ᵥ x := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.ofReal_sum, RCLike.ofReal_pow]
  exact Finset.sum_congr rfl fun i _ => (RCLike.mul_conj (x i)).symm.trans (mul_comm _ _)

theorem diagonal_adjoint_energy (A : Matrix I J F) {w : I → ℝ}
    (h : A * Aᴴ = diagonal (fun i => (w i : F))) (x : I → F) :
    ∑ j, ‖Aᴴ.mulVec x j‖ ^ 2 = ∑ i, w i * ‖x i‖ ^ 2 := by
  apply RCLike.ofReal_injective (K := F)
  rw [star_energy,Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,
    ← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,h,dotProduct,RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : (diagonal (fun i => (w i : F)) *ᵥ x) i = (w i : F) * x i := by
    simp [Matrix.mulVec, dotProduct, diagonal_apply]
  rw [hd, Pi.star_apply, RCLike.star_def, RCLike.ofReal_mul, RCLike.ofReal_pow,
    ← RCLike.mul_conj]
  ring

private theorem cap_factor (x s : ℝ) (hx : 0 ≤ x) (hs : 0 ≤ s) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ a * x * a = min x (s^2) := by
  rcases le_or_gt x (s^2) with h|h
  · exact ⟨1,zero_le_one,le_rfl,by simp [min_eq_left h]⟩
  have ht := Real.sqrt_pos.mpr ((sq_nonneg s).trans_lt h)
  refine ⟨s / Real.sqrt x,by positivity,(div_le_one ht).mpr ?_,?_⟩
  · exact Real.le_sqrt_of_sq_le h.le
  rw [min_eq_right h.le,div_mul_eq_mul_div,div_mul_div_comm,← sq,Real.sq_sqrt hx]
  have hx0 := (sq_nonneg s).trans_lt h
  field_simp

theorem singularValue_nonneg (A : Matrix I J F) (i : ℕ) : 0 ≤ singularValue A i := by
  unfold singularValue
  split
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- The output uses the sorted left singular coordinates. D acts only
on the rows and contracts every vector, including on the zero tail. -/
theorem cap_rows (A : Matrix I J F) (s : ℝ) (hs : 0 ≤ s) :
    ∃ D : Matrix (Fin (Fintype.card I)) I F,
      (∀ x : I → F, (∑ i, ‖D.mulVec x i‖ ^ 2) ≤ ∑ i, ‖x i‖ ^ 2) ∧
      (D * A) * (D * A)ᴴ = diagonal (fun i => ((min (singularSq A i) (s^2) : ℝ) : F)) := by
  obtain ⟨Q,hQ,_,h⟩ := singular_basis A
  choose a ha hb he using fun i => cap_factor (singularSq A i) s (singularSq_nonneg A i) hs
  let L := diagonal (fun i => (a i : F))
  refine ⟨L * Qᴴ,?_,?_⟩
  · intro x
    have hq : (∑ i, ‖Qᴴ.mulVec x i‖ ^ 2) ≤ ∑ i, ‖x i‖ ^ 2 := by
      have hh := matrixSqF_adjoint_frame Q hQ (Matrix.replicateCol Unit x)
      rw [← Matrix.replicateCol_mulVec] at hh
      simpa [matrixSqF] using hh
    rw [← Matrix.mulVec_mulVec]
    refine le_trans (Finset.sum_le_sum ?_) hq
    intro i _
    have hl (v) : (L *ᵥ v) i = (a i : F) * v i := by simp [L,Matrix.mulVec,dotProduct,diagonal_apply]
    rw [hl,norm_mul,RCLike.norm_ofReal,abs_of_nonneg (ha i)]
    exact pow_le_pow_left₀ (mul_nonneg (ha i) (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) (hb i)) 2
  rw [Matrix.mul_assoc L Qᴴ A, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc L (Qᴴ * A), h]
  unfold L
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [Pi.star_apply,RCLike.star_def,RCLike.conj_ofReal,← RCLike.ofReal_mul,he]

/-- Cap at index k, so that the first k rows all have this norm, and
the remaining rows keep their original norm. -/
theorem matrix_cap (A : Matrix I J F) (k : ℕ) :
    ∃ (s : ℝ) (D : Matrix (Fin (Fintype.card I)) I F),
      0 ≤ s ∧ (∀ x : I → F, (∑ i, ‖D.mulVec x i‖ ^ 2) ≤ ∑ i, ‖x i‖ ^ 2) ∧
      (∀ x : Fin (Fintype.card I) → F,
        (∑ j, ‖(D * A)ᴴ.mulVec x j‖ ^ 2) ≤ s^2 * ∑ i, ‖x i‖ ^ 2) ∧
      (k : ℝ) * s^2 ≤ matrixSqF (D*A) ∧
      ∃ B : Matrix I J F, B.rank ≤ k ∧ matrixSqF (A-B) ≤ matrixSqF (D*A) := by
  let s := singularValue A k
  have hs := singularValue_nonneg A k
  obtain ⟨D,hD,h⟩ := cap_rows A s hs
  refine ⟨s,D,hs,hD,?_,?_,?_⟩
  · intro x
    rw [diagonal_adjoint_energy _ h, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  · by_cases hk : k < Fintype.card I
    · let b : Fin (Fintype.card I) := ⟨k,hk⟩
      have hc : (∑ _i ∈ Finset.Iio b, s^2) = (k : ℝ) * s^2 := by
        rw [Finset.sum_const, nsmul_eq_mul, Fin.card_Iio]
      rw [← hc,matrixSqF]
      refine le_trans (Finset.sum_le_sum ?_)
        (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      intro i hi
      have hi' : i.val < k := (show i < b from Finset.mem_Iio.mp hi)
      rw [diagonal_row_energy _ h, ← singularValue_sq]
      exact le_min (pow_le_pow_left₀ hs (singularValue_antitone A hi'.le) _) le_rfl
    have hz : s = 0 := by simp [s,singularValue,hk]
    simpa [hz] using matrixSqF_nonneg (D*A)
  obtain ⟨B,hB,hb⟩ := (best_approximation A k).1
  refine ⟨B,hB,?_⟩
  rw [hb,matrixSqF]
  refine le_trans (Finset.sum_le_sum ?_)
    (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro i hi
  rw [diagonal_row_energy _ h, ← singularValue_sq]
  exact le_min le_rfl (pow_le_pow_left₀ (singularValue_nonneg A _)
    (singularValue_antitone A (Finset.mem_filter.mp hi).2) _)

omit [DecidableEq I] in
theorem matrixSqF_mul_contractive {U : Type} [Fintype U] (D : Matrix U I F)
    (hD : ∀ x : I → F, (∑ i, ‖D.mulVec x i‖ ^ 2) ≤ ∑ i, ‖x i‖ ^ 2)
    (M : Matrix I J F) : matrixSqF (D * M) ≤ matrixSqF M := by
  unfold matrixSqF
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := I))]
  exact Finset.sum_le_sum fun j _ => hD (M.col j)

end SimApprox
end
end

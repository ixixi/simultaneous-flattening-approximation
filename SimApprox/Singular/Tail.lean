module

public import SimApprox.Cut.Isometry
import Mathlib.Data.Fintype.Fin

/-! # Lower bound by the tail of the squared singular values

In an orthogonal row basis the diagonal of the projection onto a competing
column space consists of weights in [0,1]. Their sum is at most the rank
budget. The first k rows therefore capture at least as much energy.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {d k : ℕ} {w p : Fin d → ℝ}

/-- The leading k entries maximize a decreasing nonnegative weighted sum. -/
theorem weighted_sum_le_head (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (hs : ∑ i, p i ≤ (k : ℝ)) :
    ∑ i, w i * p i ≤ ∑ i : Fin d with i.val < k, w i := by
  by_cases hk : k < d
  · let a := w ⟨k,hk⟩
    have h (i : Fin d) :
        w i * p i ≤ (if i.val < k then w i - a else 0) + a * p i := by
      split
      · next hi =>
        have ha : a ≤ w i := hw (show i ≤ (⟨k,hk⟩ : Fin d) from hi.le)
        linarith only [mul_le_of_le_one_right (sub_nonneg.mpr ha) (hp1 i)]
      · next hi =>
        rw [zero_add]
        exact mul_le_mul_of_nonneg_right
          (hw (show (⟨k,hk⟩ : Fin d) ≤ i from le_of_not_gt hi)) (hp0 i)
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, Fin.card_filter_val_lt, min_eq_right hk.le, ← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ a from hw0 _)]
  · rw [Finset.filter_true_of_mem (fun i _ => i.isLt.trans_le (le_of_not_gt hk))]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hw0 i) (hp1 i)

/-- The uncaptured energy is at least the tail after the first k entries. -/
theorem tail_le_weighted_sum (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (hs : ∑ i, p i ≤ (k : ℝ)) :
    (∑ i : Fin d with k ≤ i.val, w i) ≤ ∑ i, w i * (1 - p i) := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => i.val < k) w
  simp only [not_lt] at h
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  linarith only [h,weighted_sum_le_head hw hw0 hp0 hp1 hs]

variable {I F : Type} [Fintype I] [RCLike F]

private theorem gram_entry (M : Matrix (Fin d) I F) (i : Fin d) :
    (M * Mᴴ) i i = ((∑ j, ‖M i j‖ ^ 2 : ℝ) : F) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, RCLike.mul_conj,
    RCLike.ofReal_sum, RCLike.ofReal_pow]

private theorem gram_entry_nonneg (M : Matrix (Fin d) I F) (i : Fin d) {a : ℝ}
    (he : (M * Mᴴ) i i = (a : F)) : 0 ≤ a := by
  have ha : a = ∑ j, ‖M i j‖ ^ 2 :=
    RCLike.ofReal_injective (K := F) (he.symm.trans (gram_entry M i))
  rw [ha]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem trace_gram (M : Matrix (Fin d) I F) :
    (matrixSqF M : F) = (M * Mᴴ).trace := by
  simp only [matrixSqF, Matrix.trace, Matrix.diag_apply, gram_entry, RCLike.ofReal_sum]

/-- With orthogonal rows the squared norm after projection is the
weighted sum of the row energies with weights given by the diagonal. -/
theorem matrixSqF_projected_diagonal (M : Matrix (Fin d) I F)
    (hM : M * Mᴴ = Matrix.diagonal (fun i => (w i : F)))
    (P : Matrix (Fin d) (Fin d) F) (hs : Pᴴ = P) (hp : P * P = P)
    (hd : ∀ i, P i i = (p i : F)) :
    matrixSqF (P * M) = ∑ i, w i * p i := by
  apply RCLike.ofReal_injective (K := F)
  rw [trace_gram, Matrix.conjTranspose_mul, hs, ← Matrix.mul_assoc, Matrix.mul_assoc P M,
    hM, Matrix.trace_mul_cycle, hp, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, hd, RCLike.ofReal_sum,
    RCLike.ofReal_mul]

/-- Eckart–Young lower bound in orthogonal row coordinates, with no
restriction on the relation between the rank budget and the dimensions. -/
theorem diagonal_tail_le (M : Matrix (Fin d) I F)
    (hM : M * Mᴴ = Matrix.diagonal (fun i => (w i : F))) (hw : Antitone w)
    (A : Matrix (Fin d) I F) (hA : A.rank ≤ k) :
    (∑ i : Fin d with k ≤ i.val, w i) ≤ matrixSqF (M-A) := by
  have hw0 (i) : 0 ≤ w i := gram_entry_nonneg M i (by rw [hM,Matrix.diagonal_apply_eq])
  obtain ⟨r,D,hr,hD,hfix⟩ := exists_column_frame A
  let P := D * Dᴴ
  let p (i : Fin d) := ∑ j, ‖D i j‖ ^ 2
  have hdiag (i) : P i i = (p i : F) := gram_entry D i
  have hs : Pᴴ = P := by simp [P]
  have hp : P * P = P := by
    unfold P
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ, hD, Matrix.one_mul]
  have hqs : (1-P)ᴴ = 1-P := by simp [hs]
  have hqp : (1-P) * (1-P) = 1-P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp, sub_self, sub_zero]
  have hqd (i) : (1-P) i i = ((1 - p i : ℝ) : F) := by
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, hdiag, RCLike.ofReal_sub, RCLike.ofReal_one]
  have hp0 (i) : 0 ≤ p i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp1 (i) : p i ≤ 1 := by
    apply sub_nonneg.mp
    exact gram_entry_nonneg (1-P) i (by rw [hqs,hqp,hqd])
  have hsum : ∑ i, p i = (r : ℝ) := by
    apply RCLike.ofReal_injective (K := F)
    change (matrixSqF D : F) = _
    rw [trace_gram, Matrix.trace_mul_comm, hD, Matrix.trace_one, Fintype.card_fin,
      RCLike.ofReal_natCast]
  have hle := tail_le_weighted_sum hw hw0 hp0 hp1
    (k := k) (hsum.trans_le (Nat.cast_le.mpr (hr.trans hA)))
  rw [← matrixSqF_projected_diagonal M hM _ hqs hqp hqd, Matrix.sub_mul, Matrix.one_mul] at hle
  have he := matrixSqF_projection_step P hs hp M M A hfix
  rw [sub_self,show matrixSqF (0 : Matrix (Fin d) I F) = 0 by simp [matrixSqF],add_zero] at he
  exact hle.trans he

end SimApprox
end
end

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One real functional for a finite family of unit arrays

The lower bound depends just on the number of arrays. The dimension of the
space of coefficients does not appear, even in the complex case.
-/

@[expose] public section
noncomputable section
namespace SimApprox

variable {H E : Type*} [Fintype H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bang's sign argument, before normalizing the signed sum. -/
theorem bang_signs (u : H → E) (hu : ∀ i, ‖u i‖ = 1) :
    ∃ v : E, ‖v‖ ≤ Fintype.card H ∧ ∀ i, 1 ≤ |inner ℝ v (u i)| := by
  classical
  let s (b : H → Bool) (i : H) := if b i then u i else -u i
  let V (b : H → Bool) := ∑ i, s b i
  obtain ⟨b, _, hm⟩ :=
    Finset.univ.exists_max_image (fun b => ‖V b‖) Finset.univ_nonempty
  have hs (i : H) : ‖s b i‖ = 1 := by
    unfold s
    split <;> simp [hu]
  refine ⟨V b, (norm_sum_le _ _).trans (by simp [hs]), fun i => ?_⟩
  let b' := fun j => if j = i then !(b j) else b j
  have he : V b' = V b - (2 : ℝ) • s b i := by
    have he' (j : H) : s b' j = s b j - (if j = i then (2 : ℝ) • s b i else 0) := by
      by_cases hj : j = i
      · subst j
        cases hb : b i <;> simp [s, b', hb, two_smul]
      · simp [s, b', hj]
    simp only [V, he', Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) (hm b' (Finset.mem_univ b')) 2
  rw [he, norm_sub_sq_real, real_inner_smul_right, norm_smul, hs, mul_one,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsquare
  have hi : 1 ≤ inner ℝ (V b) (s b i) := by linarith
  refine hi.trans ?_
  unfold s
  split
  · exact le_abs_self _
  · rw [inner_neg_right]
    exact neg_le_abs _

theorem bang_unit [Nonempty H] (u : H → E) (hu : ∀ i, ‖u i‖ = 1) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ i, 1 / (Fintype.card H : ℝ) ≤ |inner ℝ v (u i)| := by
  obtain ⟨v, hv, h⟩ := bang_signs u hu
  have hn : v ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty H›
    rintro rfl
    exact zero_lt_one.not_ge (by simpa only [inner_zero_left, abs_zero] using h i : (1 : ℝ) ≤ 0)
  have hp := norm_pos_iff.mpr hn
  refine ⟨‖v‖⁻¹ • v, ?_, fun i => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  · rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hp)]
    refine (one_div_le_one_div_of_le hp hv).trans ?_
    rw [one_div]
    exact le_mul_of_one_le_right (inv_pos.mpr hp).le (h i)

variable {ι 𝕂 : Type*} [Fintype ι] [RCLike 𝕂]

private theorem real_direction (z : ι → 𝕂) (hz : ∑ a, ‖z a‖ ^ 2 = 1) :
    ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧ ∀ v : EuclideanSpace ℝ ι,
      |inner ℝ v u| ≤ √2 * ‖∑ a, (v a : 𝕂) * z a‖ := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 fun a => RCLike.re (z a)
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 fun a => RCLike.im (z a)
  have he : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    simpa only [x, y, PiLp.toLp_apply, sq] using
      (show (∑ a, (RCLike.re (z a) * RCLike.re (z a) +
        RCLike.im (z a) * RCLike.im (z a))) = 1 by simpa only [RCLike.norm_sq_eq_def] using hz)
  have choosePart : ∃ w : EuclideanSpace ℝ ι, 1 ≤ 2 * ‖w‖ ^ 2 ∧
      ∀ v : EuclideanSpace ℝ ι, |inner ℝ v w| ≤ ‖∑ a, (v a : 𝕂) * z a‖ := by
    rcases le_total (‖x‖ ^ 2) (‖y‖ ^ 2) with hl | hl
    · refine ⟨y, by linarith, fun v => ?_⟩
      simpa only [PiLp.inner_apply, Real.inner_apply, y, PiLp.toLp_apply, map_sum,
        RCLike.im_ofReal_mul] using RCLike.abs_im_le_norm (∑ a, (v a : 𝕂) * z a)
    · refine ⟨x, by linarith, fun v => ?_⟩
      simpa only [PiLp.inner_apply, Real.inner_apply, x, PiLp.toLp_apply, map_sum,
        RCLike.re_ofReal_mul] using RCLike.abs_re_le_norm (∑ a, (v a : 𝕂) * z a)
  obtain ⟨w, hw, hb⟩ := choosePart
  have hp : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
  have hle : ‖w‖⁻¹ ≤ √2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    apply (sq_le_sq₀ zero_le_one (mul_nonneg (Real.sqrt_nonneg _) hp.le)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_pow]
    exact hw
  refine ⟨‖w‖⁻¹ • w, ?_, fun v => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  · rw [real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hp)]
    exact mul_le_mul hle (hb v) (abs_nonneg _) (Real.sqrt_nonneg _)

/-- Real unit coefficients work simultaneously for every member of a real or
complex family. The pairing on the right is linear over the original field. -/
theorem joint_functional [Nonempty H] (z : H → ι → 𝕂) (hz : ∀ i, ∑ a, ‖z i a‖ ^ 2 = 1) :
    ∃ f : ι → ℝ, (∑ a, f a ^ 2) = 1 ∧ ∀ i,
      1 / (√2 * (Fintype.card H : ℝ)) ≤ ‖∑ a, (f a : 𝕂) * z i a‖ := by
  choose u hu hb using fun i => real_direction (z i) (hz i)
  obtain ⟨v, hv, h⟩ := bang_unit u hu
  refine ⟨v, by rw [← EuclideanSpace.real_norm_sq_eq, hv, one_pow], fun i => ?_⟩
  rw [mul_comm, ← div_div, div_le_iff₀ (by positivity), mul_comm]
  exact (h i).trans (hb i v)

end SimApprox
end
end

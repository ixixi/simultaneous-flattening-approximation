module

public import SimApprox.Products.JointBounds
public import SimApprox.Algebra.Triangularize

/-! # Diagonal entries and the determinant of a joint contraction -/

@[expose] public section
noncomputable section
namespace SimApprox.Products.Sites
open Matrix

variable {r d : ℕ} {ι α H : Type} [Fintype H] [Fintype α] {F : Sites ι α H r}

private theorem shifted_range (Z P : Mat r) (z u : ℂ) (hz : z ≠ 0) (hu : z ≠ u)
    (hn : (1 - z⁻¹ • Z) ^ r * P = 0) :
    ∃ Y, (Z - u • (1 : Mat r)) * Y = P := by
  let Q : Mat r := ((z-u)⁻¹ * z) • (1 - z⁻¹ • Z)
  have hq : Q ^ r * P = 0 := by
    rw [show Q = _ from rfl, smul_pow, Matrix.smul_mul, hn, smul_zero]
  have he : (z-u)⁻¹ • (Z - u • 1) = 1 - Q := by
    apply eq_sub_iff_add_eq.mpr
    change _ + ((z-u)⁻¹ * z) • (1 - z⁻¹ • Z) = 1
    rw [← smul_smul, ← smul_add, smul_sub z, smul_smul, mul_inv_cancel₀ hz, one_smul,
      show Z - u • 1 + (z • 1 - Z) = (z-u) • (1 : Mat r) by rw [sub_smul]; abel,
      smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hu), one_smul]
  have ht : (1 - Q) * (∑ i ∈ Finset.range r, Q ^ i) = 1 - Q ^ r := by
    rw [← neg_sub Q 1, neg_mul, mul_geom_sum, neg_sub]
  refine ⟨(z-u)⁻¹ • ((∑ i ∈ Finset.range r, Q ^ i) * P),?_⟩
  rw [Matrix.mul_smul, ← Matrix.smul_mul, he, ← Matrix.mul_assoc, ht,
    Matrix.sub_mul, Matrix.one_mul, hq, sub_zero]

/-- A triangular form has no diagonal entries outside the chosen character values. -/
theorem Valid.joint_diagonal (hf : F.Valid) (e : Fin d → ι) (f : (Fin d → α) → ℝ)
    (hz : ∀ h, F.jointValue e f h ≠ 0) (Q : Mat r) (hq : Qᴴ * Q = 1)
    (ht : (Qᴴ * F.jointMatrix e f * Q).IsUpperTriangular) (i : Fin r) :
    ∃ h, F.jointValue e f h = (Qᴴ * F.jointMatrix e f * Q) i i := by
  let Z := F.jointMatrix e f
  let u := (Qᴴ * Z * Q) i i
  by_contra! hne
  choose Y hy using fun h => shifted_range Z (F.P h) (F.jointValue e f h) u (hz h) (hne h)
    (hf.joint_nil e f h (hz h))
  have h : (Z - u • 1) * (∑ h, Y h) = 1 := by
    rw [Matrix.mul_sum]
    exact (Finset.sum_congr rfl (fun h _ => hy h)).trans hf.sum
  have hu : (Qᴴ * Z * Q - u • 1).det ≠ 0 := by
    have h1 : Qᴴ * (Z - u • 1) * Q = Qᴴ * Z * Q - u • 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul,hq]
    rw [← h1, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (Matrix.det_ne_zero_of_right_inverse hq)
      (Matrix.det_ne_zero_of_right_inverse h))
      (Matrix.det_ne_zero_of_right_inverse (mul_eq_one_comm.mp hq))
  have htri : (Qᴴ * Z * Q - u • 1).IsUpperTriangular := ht.sub (blockTriangular_one.smul u)
  exact htri.det_ne_zero_iff.mp hu i (by simp [u])

theorem Valid.joint_det_lower (hf : F.Valid) (e : Fin d → ι) (f : (Fin d → α) → ℝ)
    {b : ℝ} (hb : 0 < b) (hz : ∀ h, b ≤ ‖F.jointValue e f h‖) :
    b ^ r ≤ ‖(F.jointMatrix e f).det‖ := by
  let Z := F.jointMatrix e f
  obtain ⟨Q,hq,ht⟩ := simultaneous_triangularization (fun _ : Unit => Z)
    (fun _ _ => Commute.refl _)
  have he : (Qᴴ * Z * Q).det = Z.det := by
    rw [Matrix.det_mul, Matrix.det_mul,mul_right_comm,← Matrix.det_mul,hq,Matrix.det_one,one_mul]
  change _ ≤ ‖Z.det‖
  rw [← he, Matrix.det_of_isUpperTriangular (ht ()), norm_prod]
  calc
    b ^ r = ∏ _ : Fin r, b := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun _ _ => hb.le)
      intro i _
      obtain ⟨h,hh⟩ := hf.joint_diagonal e f (fun g => norm_pos_iff.mp (hb.trans_le (hz g)))
        Q hq (ht ()) i
      exact (hz h).trans (le_of_eq (congrArg norm hh))

end SimApprox.Products.Sites
end
end

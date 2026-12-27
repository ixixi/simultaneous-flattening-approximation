module

public import SimApprox.Products.JointBounds
import SimApprox.Cut.Local

/-! # Stability of invertible matrices under a negligible perturbation -/

@[expose] public section
noncomputable section
namespace SimApprox.Products
open Matrix Filter

variable {r : ℕ} {ρ : ℕ → ℝ}

/-- A finite-dimensional perturbation bound in the Frobenius norm. -/
theorem frob_inverse_estimate (A B : Mat r) (ha : IsUnit A)
    (hd : frob (A - B) * frob A⁻¹ ≤ 1 / 2) :
    IsUnit B ∧ frob B⁻¹ ≤ 2 * frob A⁻¹ ∧
      frob (A⁻¹ - B⁻¹) ≤ frob (A - B) * frob A⁻¹ * frob B⁻¹ := by
  have hai := A.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det A).mp ha)
  have h (C : Mat r) : frob (A⁻¹ * (A-B) * C) ≤ frob (A-B) * frob A⁻¹ * frob C := by
    rw [mul_comm (frob (A-B))]
    exact (frob_mul _ _).trans (mul_le_mul_of_nonneg_right (frob_mul _ _) (frob_nonneg _))
  have hb : IsUnit B := by
    have hi : Function.Injective (LinearMap.mulLeft ℂ B) := by
      intro X Y hxy
      change B * X = B * Y at hxy
      have he : A⁻¹ * (A-B) * (X-Y) = X-Y := by
        rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_sub B,hxy,sub_self,sub_zero,
          ← Matrix.mul_assoc,hai,Matrix.one_mul]
      have hl := (h (X-Y)).trans (mul_le_mul_of_nonneg_right hd (frob_nonneg _))
      rw [he] at hl
      have hz : frob (X-Y) = 0 := by linarith [frob_nonneg (X-Y)]
      apply sub_eq_zero.mp
      apply (matrixSqF_eq_zero _).mp
      rw [← frob_sq,hz]
      norm_num
    obtain ⟨C,hc⟩ := LinearMap.surjective_of_injective hi 1
    exact IsUnit.of_mul_eq_one C hc
  have hbi := B.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det B).mp hb)
  have he : A⁻¹ * (A-B) * B⁻¹ = B⁻¹ - A⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hai, Matrix.one_mul,
      Matrix.mul_assoc, hbi, Matrix.mul_one]
  have hl := h B⁻¹
  rw [he] at hl
  refine ⟨hb,?_,?_⟩
  · have hl' := hl.trans (mul_le_mul_of_nonneg_right hd (frob_nonneg _))
    have ht := frob_add (B⁻¹-A⁻¹) A⁻¹
    rw [sub_add_cancel] at ht
    linarith
  · rw [← neg_sub B⁻¹ A⁻¹, frob_neg]
    exact hl

/-- At the original data the matrix is a unit and its inverse has moderate
growth. At the changed data only a small forward error is required. -/
structure StableUnit (ρ : ℕ → ℝ) (X Y : ℕ → Mat r) : Prop where
  unit : ∀ j, IsUnit (X j)
  moderate : Moderate ρ (fun j => frob (X j))
  inv : Moderate ρ (fun j => frob ((X j)⁻¹))
  small : Small ρ (fun j => frob (X j - Y j))

variable {X Y U V : ℕ → Mat r}

theorem StableUnit.subseq (h : StableUnit ρ X Y) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    StableUnit (ρ ∘ φ) (X ∘ φ) (Y ∘ φ) :=
  ⟨fun j => h.unit (φ j),h.moderate.subseq hφ,h.inv.subseq hφ,h.small.subseq hφ⟩

theorem StableUnit.changed (h : StableUnit ρ X Y) (hρ : IsScale ρ) :
    Moderate ρ (fun j => frob (Y j)) := by
  apply (h.moderate.add h.small.moderate hρ).mono hρ
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (frob_nonneg _)]
  have ht := frob_add (X j) (-(X j - Y j))
  rw [← sub_eq_add_neg,sub_sub_cancel,frob_neg] at ht
  exact ht.trans (le_abs_self _)

theorem moderate_frob_mul (hρ : IsScale ρ)
    (hx : Moderate ρ (fun j => frob (X j))) (hu : Moderate ρ (fun j => frob (U j))) :
    Moderate ρ (fun j => frob (X j * U j)) := by
  apply (hx.mul hu hρ).mono hρ
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (frob_nonneg _)]
  exact (frob_mul _ _).trans (le_abs_self _)

theorem StableUnit.mul (h : StableUnit ρ X Y) (g : StableUnit ρ U V) (hρ : IsScale ρ) :
    StableUnit ρ (fun j => X j * U j) (fun j => Y j * V j) := by
  refine ⟨fun j => (h.unit j).mul (g.unit j),moderate_frob_mul hρ h.moderate g.moderate,?_,?_⟩
  · simp only [Matrix.mul_inv_rev]
    exact moderate_frob_mul hρ g.inv h.inv
  · apply ((h.small.mul_moderate g.moderate hρ).add
      (g.small.mul_moderate (h.changed hρ) hρ) hρ).mono
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (frob_nonneg _),mul_comm _ (frob (Y j))]
    have ht := (frob_add ((X j - Y j) * U j) (Y j * (U j - V j))).trans
      (add_le_add (frob_mul _ _) (frob_mul _ _))
    rw [Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel] at ht
    exact ht.trans (le_abs_self _)

theorem StableUnit.inverse (h : StableUnit ρ X Y) (hρ : IsScale ρ) :
    (∀ᶠ j in atTop, IsUnit (Y j)) ∧
    Moderate ρ (fun j => frob ((Y j)⁻¹)) ∧
    Small ρ (fun j => frob ((X j)⁻¹ - (Y j)⁻¹)) := by
  have hs := h.small.mul_moderate h.inv hρ
  have he := (hs.tendsto hρ).eventually_lt_const (show (0:ℝ) < 1 / 2 by norm_num)
  have hu := he.mono fun j hj => frob_inverse_estimate (X j) (Y j) (h.unit j) hj.le
  have hm : Moderate ρ (fun j => frob ((Y j)⁻¹)) := by
    apply ((moderate_const hρ 2).mul h.inv hρ).mono hρ
    filter_upwards [hu] with j hj
    rw [abs_of_nonneg (frob_nonneg _)]
    exact hj.2.1.trans (le_abs_self _)
  refine ⟨hu.mono fun _ hj => hj.1,hm,(hs.mul_moderate hm hρ).mono ?_⟩
  filter_upwards [hu] with j hj
  rw [abs_of_nonneg (frob_nonneg _)]
  exact hj.2.2.trans (le_abs_self _)

end SimApprox.Products
end
end

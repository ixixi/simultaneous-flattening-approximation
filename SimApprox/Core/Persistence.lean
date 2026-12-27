module

public import SimApprox.Core.Recovered
public import SimApprox.Products.Normalized

/-! # Persistence of nonzero projections and distinct characters -/

@[expose] public section
noncomputable section
namespace SimApprox
open Filter Matrix

variable {r : ℕ} {H κ : Type} {ρ : ℕ → ℝ}

theorem projection_sqF_ge_one {P : Matrix (Fin r) (Fin r) ℂ}
    (hne : P ≠ 0) (hid : IsIdempotentElem P) : 1 ≤ matrixSqF P := by
  have hp := (matrixSqF_nonneg P).lt_of_ne (Ne.symm (mt (matrixSqF_eq_zero _).mp hne))
  have h := matrixSqF_mul_le P P
  rw [hid.eq] at h
  exact (mul_le_mul_iff_right₀ hp).mp (by simpa using h)

theorem projection_persists (hρ : IsScale ρ) (P Q : ℕ → Matrix (Fin r) (Fin r) ℂ)
    (hne : ∀ j, P j ≠ 0) (hid : ∀ j, IsIdempotentElem (P j))
    (h : ∀ i k, Small ρ (fun j => ‖Q j i k - P j i k‖)) :
    ∀ᶠ j in atTop, Q j ≠ 0 := by
  have hs : Small ρ (fun j => matrixSqF (Q j - P j)) := by
    unfold matrixSqF
    refine small_finite_sum hρ fun i => small_finite_sum hρ fun k => ?_
    simp only [Matrix.sub_apply,sq]
    exact (h i k).mul_moderate (h i k).moderate hρ
  filter_upwards [hs 1,hρ.eventually_lt_one] with j hj hj' he
  have heq : matrixSqF (Q j - P j) = matrixSqF (P j) := by simp [he,matrixSqF]
  rw [heq,pow_one] at hj
  exact hj'.not_ge ((projection_sqF_ge_one (hne j) (hid j)).trans ((le_abs_self _).trans hj))

theorem separation_persists (hρ : IsScale ρ) (l m : ℕ → H → κ → ℂ)
    (hl : ∀ h k, h ≠ k → ∃ a, Apart ρ (fun j => ‖l j h a - l j k a‖))
    (hm : ∀ h a, Small ρ (fun j => ‖m j h a - l j h a‖)) :
    ∀ h k, h ≠ k → ∃ a, Apart ρ (fun j => ‖m j h a - m j k a‖) := by
  intro h k hne
  obtain ⟨a,ha⟩ := hl h k hne
  refine ⟨a,ha.perturb (((hm h a).add (hm k a) hρ).mono ?_) hρ⟩
  refine Eventually.of_forall fun j => ?_
  rw [abs_sub_comm]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [show m j h a - m j k a - (l j h a - l j k a) =
    m j h a - l j h a - (m j k a - l j k a) by abel]
  exact (norm_sub_le _ _).trans (le_abs_self _)

variable [Fintype H] [DecidableEq H]

theorem primary_persists (hρ : IsScale ρ)
    (T : ℕ → κ → Products.Mat r) (l m : ℕ → H → κ → ℂ)
    (P Q : ℕ → H → Products.Mat r)
    (hl : ∀ h k, h ≠ k → ∃ a, Apart ρ (fun j => ‖l j h a - l j k a‖))
    (hm : ∀ h a, Small ρ (fun j => ‖m j h a - l j h a‖))
    (hne : ∀ j h, P j h ≠ 0) (hid : ∀ j h, IsIdempotentElem (P j h))
    (hq : ∀ h i k, Small ρ (fun j => ‖Q j h i k - P j h i k‖))
    (hs : ∀ j, Products.Laws (T j) (m j) (Q j)) :
    ∀ᶠ j in atTop, Function.Injective (m j) ∧ PrimaryDecomposition (T j) (m j) (Q j) := by
  have hi : ∀ᶠ j in atTop, ∀ h k, h ≠ k → m j h ≠ m j k := by
    refine eventually_all.mpr fun h => eventually_all.mpr fun k => ?_
    by_cases he : h = k
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    obtain ⟨a,ha⟩ := separation_persists hρ l m hl hm h k he
    filter_upwards [ha.eventually_ne hρ] with j hj _ heq
    exact hj (by rw [heq,sub_self,norm_zero])
  have hn : ∀ᶠ j in atTop, ∀ h, Q j h ≠ 0 := eventually_all.mpr fun h =>
    projection_persists hρ _ _ (fun j => hne j h) (fun j => hid j h) (hq h)
  filter_upwards [hi,hn] with j hij hnj
  have hinj : Function.Injective (m j) := fun h k => not_imp_not.mp (hij h k)
  have hw := hs j
  exact ⟨hinj,recovered_projection_mem hinj hw.comm hw.sum hw.mixed,hnj,
    fun h => (hw.mul h h).trans (ite_eq_left rfl),hw.mul,hw.sum,hw.comm,hw.mixed⟩

end SimApprox
end
end

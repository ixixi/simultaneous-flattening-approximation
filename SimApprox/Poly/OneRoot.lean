module

public import SimApprox.Scale.Bounds
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A nearby real root of a specialized polynomial

Use an exact quadratic remainder at a single trial step. Its control follows
by induction over a fixed polynomial even when the specialization changes.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Filter Polynomial

variable {A : Type*} [CommRing A] {ρ z : ℕ → ℝ} {f : ℕ → A →+* ℝ}

/-- The remainder estimate needs no bound on a whole interval. -/
theorem moderate_remainder (P : A[X]) (hρ : IsScale ρ)
    (hf : ∀ a, Moderate ρ (fun j => f j a)) (hz : Moderate ρ z)
    {t : ℕ → ℝ} (ht : Moderate ρ t) :
    ∃ r : ℕ → ℝ, Moderate ρ r ∧ ∀ j,
      P.eval₂ (f j) (z j + t j) = P.eval₂ (f j) (z j) +
        t j * P.derivative.eval₂ (f j) (z j) + t j ^ 2 * r j := by
  suffices ∀ Q : A[X], Moderate ρ (fun j => Q.eval₂ (f j) (z j)) ∧
      Moderate ρ (fun j => Q.derivative.eval₂ (f j) (z j)) ∧
      ∃ r : ℕ → ℝ, Moderate ρ r ∧ ∀ j,
        Q.eval₂ (f j) (z j + t j) = Q.eval₂ (f j) (z j) +
          t j * Q.derivative.eval₂ (f j) (z j) + t j ^ 2 * r j from (this P).2.2
  intro Q
  induction Q using Polynomial.induction_on with
  | C a =>
    refine ⟨by simpa using hf a, by simpa using moderate_const hρ 0,
      fun _ => 0, moderate_const hρ 0, fun _ => by simp⟩
  | add Q R hQ hR =>
    obtain ⟨v, d, r, hr, he⟩ := hQ
    obtain ⟨w, e, s, hs, hg⟩ := hR
    refine ⟨by simpa only [eval₂_add] using v.add w hρ,
      by simpa only [map_add, eval₂_add] using d.add e hρ,
      _, hr.add hs hρ, fun j => ?_⟩
    simp only [map_add, eval₂_add, he, hg]
    ring
  | monomial n a ih =>
    obtain ⟨v, d, r, hr, he⟩ := ih
    rw [pow_succ, ← mul_assoc]
    refine ⟨by simpa only [eval₂_mul_X] using v.mul hz hρ,
      by simpa only [derivative_mul, derivative_X, mul_one, eval₂_add, eval₂_mul_X]
        using (d.mul hz hρ).add v hρ,
      _, (hr.mul (hz.add ht hρ) hρ).add d hρ, fun j => ?_⟩
    rw [eval₂_mul_X, he, eval₂_mul_X, derivative_mul (g := X), derivative_X, mul_one, eval₂_add, eval₂_mul_X]
    ring

/-- The trial value is on the other side of zero. This also covers c = 0. -/
private theorem trial_sign (c b r : ℝ) (hb : b ≠ 0) (hs : c * (4 * b⁻¹ ^ 2 * r) ≤ 1) :
    c * (c + c * (-2 * b⁻¹) * b + (c * (-2 * b⁻¹)) ^ 2 * r) ≤ 0 := by
  have he : c * (-2 * b⁻¹) * b = -2 * c := by field_simp
  rw [he]
  have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) (sub_nonpos.mpr hs)
  convert hn using 1
  ring

private theorem root_between (p : ℝ → ℝ) (hp : Continuous p) (x t : ℝ)
    (hs : p x * p (x + t) ≤ 0) :
    ∃ w, |w - x| ≤ |t| ∧ p w = 0 := by
  have hmem : (0 : ℝ) ∈ Set.uIcc (p x) (p (x + t)) := by
    rw [Set.mem_uIcc]
    rcases mul_nonpos_iff.mp hs with h | h
    · exact .inr h.symm
    · exact .inl h
  obtain ⟨w, hw, hzero⟩ := intermediate_value_uIcc hp.continuousOn hmem
  refine ⟨w, abs_le.mpr ?_, hzero⟩
  have h₁ := le_abs_self t
  have h₂ := neg_le_abs t
  rcases Set.mem_uIcc.mp hw with ⟨a,b⟩ | ⟨a,b⟩ <;> constructor <;> linarith

/-- A negligible residual and a derivative separated from zero by a power
give an exact real root on the tail, within a negligible displacement. -/
theorem near_root (P : A[X]) (hρ : IsScale ρ)
    (hf : ∀ a, Moderate ρ (fun j => f j a)) (hz : Moderate ρ z)
    (hs : Small ρ (fun j => P.eval₂ (f j) (z j)))
    (hd : Apart ρ (fun j => P.derivative.eval₂ (f j) (z j))) :
    ∃ w : ℕ → ℝ, Small ρ (fun j => w j - z j) ∧ ∀ᶠ j in atTop, P.eval₂ (f j) (w j) = 0 := by
  let c := fun j => P.eval₂ (f j) (z j)
  let b := fun j => P.derivative.eval₂ (f j) (z j)
  let t := fun j => c j * (-2 * (b j)⁻¹)
  have hi : Moderate ρ (fun j => (b j)⁻¹) := hd.moderate_inv hρ
  have ht : Small ρ t := hs.mul_moderate ((moderate_const hρ _).mul hi hρ) hρ
  obtain ⟨r, hr, he⟩ := moderate_remainder P hρ hf hz ht.moderate
  have herr : Small ρ (fun j => c j * (4 * (b j)⁻¹ ^ 2 * r j)) :=
    hs.mul_moderate (((moderate_const hρ _).mul (hi.pow hρ 2) hρ).mul hr hρ) hρ
  have roots : ∀ᶠ j in atTop, ∃ w, |w - z j| ≤ |t j| ∧ P.eval₂ (f j) w = 0 := by
    filter_upwards [hd.eventually_ne hρ, herr 0] with j hb hj
    apply root_between _ (P.continuous_eval₂ (f j))
    rw [he]
    rw [pow_zero] at hj
    exact trial_sign _ _ _ hb ((le_abs_self _).trans hj)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp roots
  have hall : ∀ j, ∃ w, J ≤ j → |w - z j| ≤ |t j| ∧ P.eval₂ (f j) w = 0 := by
    intro j
    by_cases hj : J ≤ j
    · obtain ⟨w, hw⟩ := hJ j hj
      exact ⟨w, fun _ => hw⟩
    · exact ⟨z j, fun h => (hj h).elim⟩
  choose w hw using hall
  exact ⟨w, ht.mono (eventually_atTop.mpr ⟨J, fun j hj => (hw j hj).1⟩),
    eventually_atTop.mpr ⟨J, fun j hj => (hw j hj).2⟩⟩

end SimApprox
end
end

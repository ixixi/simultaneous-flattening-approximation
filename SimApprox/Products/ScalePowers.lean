module

public import SimApprox.Scale.Uniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs

/-! # Real powers in the scale convention

The integer bounds defining negligibility are equivalent to little-o
relative to every positive real power. This also holds for the maximum
over a varying finite family.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Filter Asymptotics

variable {ρ u : ℕ → ℝ}

/-- The real-power formulation of negligibility in Section 3. -/
theorem small_iff_isLittleO_rpow (hρ : IsScale ρ) :
    Small ρ u ↔ ∀ a : ℝ, 0 < a → u =o[atTop] (fun j => ρ j ^ a) := by
  constructor
  · intro hu a _
    obtain ⟨n,hn⟩ := exists_nat_gt a
    apply isLittleO_iff.mpr
    intro c hc
    filter_upwards [hu (n+1),hρ.eventually_lt_one,hρ.tendsto.eventually_lt_const hc]
      with j hj h₁ h₂
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hρ.pos j).le a)]
    have h := Real.rpow_le_rpow_of_exponent_ge (hρ.pos j) h₁.le hn.le
    rw [Real.rpow_natCast] at h
    rw [pow_succ] at hj
    rw [mul_comm c]
    exact hj.trans (mul_le_mul h h₂.le (hρ.pos j).le (Real.rpow_nonneg (hρ.pos j).le _))
  · intro hu n
    have h := (hu ((n+1 : ℕ) : ℝ) (by positivity)).bound zero_lt_one
    filter_upwards [h,hρ.eventually_lt_one] with j hj h₁
    rw [Real.norm_eq_abs,one_mul,Real.norm_eq_abs,Real.rpow_natCast,
      abs_of_nonneg (pow_pos (hρ.pos j) _).le] at hj
    exact hj.trans (pow_le_pow_of_le_one (hρ.pos j).le h₁.le (Nat.le_succ n))

theorem uniformSmall_iff_isLittleO_rpow {I : ℕ → Type*} [∀ j, Fintype (I j)]
    {v : (j : ℕ) → I j → ℝ} (hρ : IsScale ρ) :
    UniformSmall ρ v ↔ ∀ a : ℝ, 0 < a → maxAbs v =o[atTop] (fun j => ρ j ^ a) :=
  (uniformSmall_iff_maxAbs hρ).trans (small_iff_isLittleO_rpow hρ)

end SimApprox
end
end

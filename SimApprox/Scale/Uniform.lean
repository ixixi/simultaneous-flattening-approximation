module

public import SimApprox.Scale.Bounds

/-! # Estimates uniform in varying finite families

The maximum includes zero, so even empty fibres are allowed. Only the estimate
for a sum needs a bound on the cardinalities.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Filter

variable {ρ : ℕ → ℝ} {ι : ℕ → Type*} {u : (j : ℕ) → ι j → ℝ}

def UniformSmall (ρ : ℕ → ℝ) (u : (j : ℕ) → ι j → ℝ) : Prop :=
  ∀ k : ℕ, ∀ᶠ j in atTop, ∀ i, |u j i| ≤ ρ j ^ k

theorem UniformSmall.subseq (hu : UniformSmall ρ u) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    UniformSmall (ι := ι ∘ φ) (ρ ∘ φ) (fun j => u (φ j)) :=
  fun k => hφ.tendsto_atTop.eventually (hu k)

section
variable [∀ j, Fintype (ι j)]

def maxAbs (u : (j : ℕ) → ι j → ℝ) (j : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Option (ι j) => i.elim 0 fun a => |u j a|)

theorem maxAbs_nonneg (u : (j : ℕ) → ι j → ℝ) (j : ℕ) : 0 ≤ maxAbs u j :=
  Finset.le_sup' (fun i : Option (ι j) => i.elim 0 fun a => |u j a|) (Finset.mem_univ none)

theorem le_maxAbs (u : (j : ℕ) → ι j → ℝ) (j : ℕ) (i : ι j) : |u j i| ≤ maxAbs u j :=
  Finset.le_sup' (fun x : Option (ι j) => x.elim 0 fun a => |u j a|) (Finset.mem_univ (some i))

theorem uniformSmall_iff_maxAbs (h : IsScale ρ) : UniformSmall ρ u ↔ Small ρ (maxAbs u) := by
  constructor
  · intro hu k
    filter_upwards [hu k] with j hj
    rw [abs_of_nonneg (maxAbs_nonneg _ _), maxAbs, Finset.sup'_le_iff]
    rintro (_ | i) _
    · exact (pow_pos (h.pos j) k).le
    · exact hj i
  · intro hu k
    filter_upwards [hu k] with j hj i
    exact (le_maxAbs u j i).trans ((le_abs_self _).trans hj)

/-- A negligible error at every site permits a sum over moderately many sites. -/
theorem UniformSmall.sum (hu : UniformSmall ρ u) (h : IsScale ρ)
    (hc : Moderate ρ (fun j => (Fintype.card (ι j) : ℝ))) :
    Small ρ (fun j => ∑ i, u j i) := by
  apply (((uniformSmall_iff_maxAbs h).mp hu).mul_moderate hc h).mono
  refine Eventually.of_forall fun j => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (maxAbs u j) (fun i _ => le_maxAbs u j i)).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul, mul_comm]
  exact le_abs_self _

end

theorem small_finite_sum {α : Type*} [Fintype α] {f : ℕ → α → ℝ}
    (h : IsScale ρ) (hf : ∀ i, Small ρ (fun j => f j i)) : Small ρ (fun j => ∑ i, f j i) :=
  UniformSmall.sum (ι := fun _ => α) (u := f)
    (fun k => eventually_all.mpr fun i => hf i k) h (moderate_const h _)

end SimApprox
end
end

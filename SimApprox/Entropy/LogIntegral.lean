module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recovering logarithms from resolvent inequalities

Use s = t/(1+t) to work on the compact interval [0,1]. A term with weight
zero contributes zero everywhere, including at a vanishing denominator.
Only pairs with nonzero weight require positive spectral values.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Finset Real MeasureTheory

/-- Derivative of the weighted logarithm along the segment from q to p. -/
def logKernel (u p q s : ℝ) : ℝ := u * ((p-q) / (q + s * (p-q)))

private theorem segment_pos {p q s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : s ∈ Set.uIcc (0 : ℝ) 1) : 0 < q + s * (p-q) := by
  rw [Set.uIcc_of_le zero_le_one] at hs
  rcases hs.1.eq_or_lt with h|h
  · simpa [← h] using hq
  linarith only [mul_pos h hp,mul_nonneg (sub_nonneg.mpr hs.2) hq.le]

theorem logKernel_integrable {u p q : ℝ} (h : u ≠ 0 → 0 < p ∧ 0 < q) :
    IntervalIntegrable (logKernel u p q) volume 0 1 := by
  by_cases hu : u = 0
  · rw [show logKernel u p q = fun _ => 0 by funext s; simp [logKernel,hu]]
    exact intervalIntegrable_const
  obtain ⟨hp,hq⟩ := h hu
  apply ContinuousOn.intervalIntegrable
  unfold logKernel
  exact continuousOn_const.mul (continuousOn_const.div
    (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
    (fun _ hs => (segment_pos hp hq hs).ne'))

theorem logKernel_integral {u p q : ℝ} (h : u ≠ 0 → 0 < p ∧ 0 < q) :
    (∫ s in (0:ℝ)..1, logKernel u p q s) = u * (log p - log q) := by
  by_cases hu : u = 0
  · simp [logKernel,hu]
  obtain ⟨hp,hq⟩ := h hu
  let f := fun s : ℝ => u * log (q + s * (p-q))
  have hd (s) (hs : s ∈ Set.uIcc (0:ℝ) 1) : HasDerivAt f (logKernel u p q s) s := by
    have ha : HasDerivAt (fun y => q + y * (p-q)) (p-q) s := by
      simpa using (((hasDerivAt_id' s).mul_const (p-q)).const_add q)
    exact (ha.log (segment_pos hp hq hs).ne').const_mul u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (logKernel_integrable h)]
  simp [f,mul_sub]

private theorem kernel_resolvent {u p q s : ℝ} (h : u ≠ 0 → 0 < p ∧ 0 < q)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    u * p / (q + s / (1-s) * p) = (1-s) * u + (1-s)^2 * logKernel u p q s := by
  by_cases hu : u = 0
  · simp [logKernel,hu]
  obtain ⟨hp,hq⟩ := h hu
  have h₀ := sub_pos.mpr hs.2
  have h₁ := segment_pos hp hq
    (show s ∈ Set.uIcc (0:ℝ) 1 by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hs.1.le,hs.2.le⟩)
  have he : q + s / (1-s) * p = (q + s * (p-q)) / (1-s) := by
    field_simp
    ring
  rw [he,logKernel]
  field_simp
  ring

variable {ι κ : Type} [Fintype ι] [Fintype κ] {u p q : ι → ℝ} {v x y : κ → ℝ}

private theorem kernel_sum_integrable (h : ∀ i, u i ≠ 0 → 0 < p i ∧ 0 < q i) :
    IntervalIntegrable (fun s => ∑ i, logKernel (u i) (p i) (q i) s) volume 0 1 := by
  rw [show (fun s => ∑ i, logKernel (u i) (p i) (q i) s) =
    ∑ i, logKernel (u i) (p i) (q i) by funext s; rw [Finset.sum_apply]]
  exact IntervalIntegrable.sum univ
    (f := fun i => logKernel (u i) (p i) (q i)) (fun i _ => logKernel_integrable (h i))

theorem logKernel_sum_integral (h : ∀ i, u i ≠ 0 → 0 < p i ∧ 0 < q i) :
    (∫ s in (0:ℝ)..1, ∑ i, logKernel (u i) (p i) (q i) s) =
      ∑ i, u i * (log (p i) - log (q i)) := by
  rw [intervalIntegral.integral_finsetSum
    (f := fun i => logKernel (u i) (p i) (q i)) (fun i _ => logKernel_integrable (h i))]
  exact sum_congr rfl fun i _ => logKernel_integral (h i)


private theorem sum_resolvent (h : ∀ i, u i ≠ 0 → 0 < p i ∧ 0 < q i)
    {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    (∑ i, u i * p i / (q i + s / (1-s) * p i)) =
      (1-s) * ∑ i, u i + (1-s)^2 * ∑ i, logKernel (u i) (p i) (q i) s := by
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => kernel_resolvent (h i) hs

/-- Finite relative entropy comparison. In a spectral decomposition u is
the product of a density eigenvalue and the squared overlap. The two
resolvent sums may have different finite indexing types. -/
theorem log_sum_le_of_resolvent
    (hu : ∀ i, u i ≠ 0 → 0 < p i ∧ 0 < q i)
    (hv : ∀ j, v j ≠ 0 → 0 < x j ∧ 0 < y j)
    (hm : ∑ i, u i = ∑ j, v j)
    (hr : ∀ t : ℝ, 0 < t →
      ∑ i, u i * p i / (q i + t * p i) ≤ ∑ j, v j * x j / (y j + t * x j)) :
    ∑ i, u i * (log (p i) - log (q i)) ≤ ∑ j, v j * (log (x j) - log (y j)) := by
  rw [← logKernel_sum_integral hu,← logKernel_sum_integral hv]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (kernel_sum_integrable hu) (kernel_sum_integrable hv) ?_
  intro s hs
  have ht := sub_pos.mpr hs.2
  have he := hr (s / (1-s)) (div_pos hs.1 ht)
  rw [sum_resolvent hu hs,sum_resolvent hv hs,hm] at he
  exact (mul_le_mul_iff_right₀ (pow_pos ht 2)).mp (le_of_add_le_add_left he)

end SimApprox
end
end

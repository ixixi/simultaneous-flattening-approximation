module

public import SimApprox.Scale.Subseq

/-! # Arithmetic of the scale estimates -/

@[expose] public section
noncomputable section
namespace SimApprox
open Filter Topology

variable {ρ u v : ℕ → ℝ}

theorem Small.mono (hu : Small ρ u) (hv : ∀ᶠ j in atTop, |v j| ≤ |u j|) : Small ρ v :=
  fun k => (hv.and (hu k)).mono fun _ b => b.1.trans b.2

theorem Small.tendsto (hu : Small ρ u) (h : IsScale ρ) : Tendsto u atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h.tendsto (Eventually.of_forall fun j => abs_nonneg _) ?_
  simpa using hu 1

theorem Small.moderate (hu : Small ρ u) : Moderate ρ u := by
  refine ⟨0, ?_⟩
  simpa using hu 0

theorem small_zero (h : IsScale ρ) : Small ρ (fun _ => 0) :=
  fun k => Eventually.of_forall fun j => by simpa using (pow_pos (h.pos j) k).le

theorem moderate_const (h : IsScale ρ) (c : ℝ) : Moderate ρ (fun _ => c) := by
  have ht : Tendsto (fun j => |c| * ρ j) atTop (𝓝 0) := by
    simpa using h.tendsto.const_mul |c|
  refine ⟨1, ?_⟩
  simpa using (ht.eventually_lt_const zero_lt_one).mono (fun _ b => b.le)

theorem Moderate.mono (hu : Moderate ρ u) (h : IsScale ρ)
    (hv : ∀ᶠ j in atTop, |v j| ≤ |u j|) : Moderate ρ v := by
  obtain ⟨k, hk⟩ := hu
  refine ⟨k, ?_⟩
  filter_upwards [hk, hv] with j hj hj'
  exact (mul_le_mul_of_nonneg_right hj' (pow_pos (h.pos j) k).le).trans hj

theorem Moderate.mul (hu : Moderate ρ u) (hv : Moderate ρ v) (h : IsScale ρ) :
    Moderate ρ (fun j => u j * v j) := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  refine ⟨a + b, ?_⟩
  filter_upwards [ha, hb] with j h₁ h₂
  rw [abs_mul, pow_add, mul_mul_mul_comm]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (pow_pos (h.pos j) b).le) h₁).trans h₂

theorem Moderate.pow (hu : Moderate ρ u) (h : IsScale ρ) (k : ℕ) :
    Moderate ρ (fun j => u j ^ k) := by
  induction k with
  | zero => simpa using moderate_const h 1
  | succ k ih => simpa only [pow_succ] using ih.mul hu h

theorem IsScale.eventually_half (h : IsScale ρ) : ∀ᶠ j in atTop, ρ j + ρ j ≤ 1 := by
  have ht : Tendsto (fun j => ρ j + ρ j) atTop (𝓝 0) := by simpa using h.tendsto.add h.tendsto
  exact (ht.eventually_lt_const zero_lt_one).mono fun _ b => b.le

theorem Small.add (hu : Small ρ u) (hv : Small ρ v) (h : IsScale ρ) :
    Small ρ (fun j => u j + v j) := by
  intro k
  filter_upwards [hu (k+1), hv (k+1), h.eventually_half] with j h₁ h₂ hh
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [pow_succ, ← mul_add]
  exact mul_le_of_le_one_right (pow_pos (h.pos j) k).le hh

theorem Small.neg (hu : Small ρ u) : Small ρ (fun j => -u j) :=
  hu.mono (Eventually.of_forall fun _ => (abs_neg _).le)

theorem Small.sub (hu : Small ρ u) (hv : Small ρ v) (h : IsScale ρ) :
    Small ρ (fun j => u j - v j) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg h

theorem Moderate.add (hu : Moderate ρ u) (hv : Moderate ρ v) (h : IsScale ρ) :
    Moderate ρ (fun j => u j + v j) := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  refine ⟨max a b + 1, ?_⟩
  filter_upwards [ha, hb, h.eventually_lt_one, h.eventually_half] with j h₁ h₂ h1 hh
  have step (x : ℝ) (k : ℕ) (hk : k ≤ max a b) (hx : |x| * ρ j ^ k ≤ 1) :
      |x| * ρ j ^ (max a b + 1) ≤ ρ j := by
    rw [pow_succ, ← mul_assoc]
    exact mul_le_of_le_one_left (h.pos j).le
      ((mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (h.pos j).le h1.le hk) (abs_nonneg _)).trans hx)
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_pos (h.pos j) _).le).trans ?_
  rw [add_mul]
  exact (add_le_add (step _ _ (le_max_left _ _) h₁) (step _ _ (le_max_right _ _) h₂)).trans hh

theorem Moderate.neg (hu : Moderate ρ u) : Moderate ρ (fun j => -u j) := by
  simpa [Moderate] using hu

theorem Moderate.sub (hu : Moderate ρ u) (hv : Moderate ρ v) (h : IsScale ρ) :
    Moderate ρ (fun j => u j - v j) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg h

theorem Small.mul_moderate (hu : Small ρ u) (hv : Moderate ρ v) (h : IsScale ρ) :
    Small ρ (fun j => u j * v j) := by
  obtain ⟨b, hb⟩ := hv
  intro k
  filter_upwards [hu (k + b), hb] with j h₁ h₂
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans ?_
  rw [pow_add, mul_assoc, mul_comm (ρ j ^ b)]
  exact mul_le_of_le_one_right (pow_pos (h.pos j) k).le h₂

theorem Small.sqrt (hu : Small ρ u) (h : IsScale ρ) : Small ρ (fun j => √(u j)) := by
  intro k
  filter_upwards [hu (k * 2)] with j hj
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff, ← pow_mul]
  exact ⟨(pow_pos (h.pos j) k).le, (le_abs_self _).trans hj⟩

theorem Moderate.sqrt (hu : Moderate ρ u) (h : IsScale ρ) :
    Moderate ρ (fun j => √(u j)) := by
  obtain ⟨k, hk⟩ := hu
  refine ⟨k, ?_⟩
  filter_upwards [hk, h.eventually_lt_one] with j hj h1
  have hp := (pow_pos (h.pos j) k).le
  rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq hp, ← Real.sqrt_mul' _ (sq_nonneg _)]
  apply Real.sqrt_le_iff.mpr
  rw [one_pow, ← pow_mul]
  refine ⟨zero_le_one, le_trans ?_ hj⟩
  exact mul_le_mul (le_abs_self _) (pow_le_pow_of_le_one (h.pos j).le h1.le (by omega))
    (pow_pos (h.pos j) _).le (abs_nonneg _)

theorem Apart.eventually_ne (hu : Apart ρ u) (h : IsScale ρ) :
    ∀ᶠ j in atTop, u j ≠ 0 := by
  obtain ⟨k, hk⟩ := hu
  exact hk.mono fun j hj => abs_pos.mp ((pow_pos (h.pos j) k).trans_le hj)

theorem Apart.moderate_inv (hu : Apart ρ u) (h : IsScale ρ) :
    Moderate ρ (fun j => (u j)⁻¹) := by
  obtain ⟨k, hk⟩ := hu
  refine ⟨k, ?_⟩
  filter_upwards [hk] with j hj
  rw [abs_inv, inv_mul_le_one₀ ((pow_pos (h.pos j) k).trans_le hj)]
  exact hj

/-- A negligible change cannot destroy a power lower bound. -/
theorem Apart.perturb (hu : Apart ρ u) (hv : Small ρ (fun j => u j - v j)) (h : IsScale ρ) :
    Apart ρ v := by
  obtain ⟨k, hk⟩ := hu
  refine ⟨k + 1, ?_⟩
  filter_upwards [hk, hv (k+1), h.eventually_half] with j hj hdiff hh
  have hsum : ρ j ^ (k+1) + ρ j ^ (k+1) ≤ ρ j ^ k := by
    rw [pow_succ, ← mul_add]
    exact mul_le_of_le_one_right (pow_pos (h.pos j) k).le hh
  have ht : |u j| ≤ |u j - v j| + |v j| := by simpa using abs_sub_le (u j) (v j) 0
  exact le_of_add_le_add_left
    (hsum.trans (hj.trans (ht.trans (add_le_add_left hdiff _))))

end SimApprox
end
end

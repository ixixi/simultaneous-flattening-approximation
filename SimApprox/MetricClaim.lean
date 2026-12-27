module

public import SimApprox.Distance

/-! # Equivalence of the two formulations of Theorem 1.1 -/

@[expose] public section
noncomputable section
namespace SimApprox

variable {F : Type} [RCLike F] {n N d : ℕ} {m : Fin d → ℕ} {C K : ℝ}

/-- Equation (1), in orthonormal coordinates. -/
def MetricClaim (F : Type) [RCLike F] (n N : ℕ) (C : ℝ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (m : Fin d → ℕ), (∀ i, 0 < m i) →
    ∀ X : Arr F m, sqF X = 1 →
      jointError n X ≤ C * Real.sqrt d * maxError n X ^ (1 / (N : ℝ))

theorem fieldClaim_iff_error (hK : 0 ≤ K) :
    FieldClaim F n N K ↔
    ∀ (d : ℕ), 2 ≤ d → ∀ (m : Fin d → ℕ), (∀ i, 0 < m i) →
      ∀ X : Arr F m, sqF X = 1 →
        (jointError n X ^ 2)^N ≤ K * (d : ℝ)^N * maxError n X ^ 2 := by
  constructor
  · intro h d hd m hm X hX
    obtain ⟨Y,hY,he⟩ := h d hd m hm X hX _ (sq_nonneg _) (cutwise_iff_maxError.mpr le_rfl)
    exact (pow_le_pow_left₀ (sq_nonneg _) (jointError_sq_le X hY) N).trans he
  intro h d hd m hm X hX η _ hw
  obtain ⟨Y,hY,he⟩ := jointError_attained n X
  refine ⟨Y,hY,?_⟩
  rw [he]
  exact (h d hd m hm X hX).trans (mul_le_mul_of_nonneg_left (cutwise_iff_maxError.mp hw)
    (mul_nonneg (by assumption) (by positivity)))

theorem metric_bound_iff (hN : 1 ≤ N) (hC : 0 < C) (X : Arr F m)
    {ε : ℝ} (hx : 0 ≤ ε) :
    jointError n X ≤ C * Real.sqrt d * ε ^ (1 / (N : ℝ)) ↔
    (jointError n X ^ 2)^N ≤ C^(2*N) * (d : ℝ)^N * ε^2 := by
  have hn : N ≠ 0 := by omega
  rw [← pow_le_pow_iff_left₀ (jointError_nonneg n X) (by positivity) (show 2*N ≠ 0 by omega),
    mul_pow, mul_pow, pow_mul, pow_mul C, pow_mul (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _),
    ← pow_mul C, Nat.mul_comm 2 N, pow_mul (ε ^ _), one_div,
    Real.rpow_inv_natCast_pow hx hn]

theorem metricClaim_iff_fieldClaim (hN : 1 ≤ N) (hC : 0 < C) :
    MetricClaim F n N C ↔ FieldClaim F n N (C ^ (2*N)) := by
  rw [fieldClaim_iff_error (by positivity)]
  unfold MetricClaim
  refine forall_congr' fun d => forall_congr' fun _ => forall_congr' fun m =>
    forall_congr' fun _ => forall_congr' fun X => forall_congr' fun _ => ?_
  exact metric_bound_iff hN hC X (maxError_nonneg _ _)

theorem simultaneous_iff_metric (n : ℕ) :
    (∃ (N : ℕ) (K : ℝ), 1 ≤ N ∧ 0 < K ∧ FieldClaim ℝ n N K ∧ FieldClaim ℂ n N K) ↔
    (∃ (N : ℕ) (C : ℝ), 1 ≤ N ∧ 0 < C ∧ MetricClaim ℝ n N C ∧ MetricClaim ℂ n N C) := by
  constructor
  · rintro ⟨N,K,hN,hK,hr,hc⟩
    let C : ℝ := K ^ (((2*N : ℕ) : ℝ)⁻¹)
    have hC : 0 < C := Real.rpow_pos_of_pos hK _
    have he : C^(2*N) = K := Real.rpow_inv_natCast_pow hK.le (by omega)
    refine ⟨N,C,hN,hC,?_⟩
    rw [metricClaim_iff_fieldClaim hN hC, metricClaim_iff_fieldClaim hN hC, he]
    exact ⟨hr,hc⟩
  rintro ⟨N,C,hN,hC,hr,hc⟩
  exact ⟨N,_,hN, pow_pos hC _, (metricClaim_iff_fieldClaim hN hC).mp hr,
    (metricClaim_iff_fieldClaim hN hC).mp hc⟩

theorem sqF_smul (a : F) (X : Arr F m) :
    sqF (a • X) = ‖a‖^2 * sqF X := by
  simp only [sqF, Pi.smul_apply, norm_smul, mul_pow, Finset.mul_sum]

theorem rankDistance_smul_le {a : F} (ha : a ≠ 0) (n : ℕ) (X : Arr F m)
    (B : Set (Finset (Fin d))) :
    rankDistance n (a • X) B ≤ ‖a‖ * rankDistance n X B := by
  obtain ⟨Y,hY,he⟩ := rankDistance_attained n X B
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (show 0 ≤ rankDistance n X B from Metric.infDist_nonneg))
  rw [mul_pow, ← he, ← sqF_smul, smul_sub]
  apply rankDistance_sq_le
  intro S hS
  change (a • flat S Y).rank ≤ n
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ha)]
  exact hY S hS

theorem rankDistance_smul {a : F} (ha : a ≠ 0) (n : ℕ) (X : Arr F m)
    (B : Set (Finset (Fin d))) :
    rankDistance n (a • X) B = ‖a‖ * rankDistance n X B := by
  apply le_antisymm (rankDistance_smul_le ha n X B)
  have h := rankDistance_smul_le (inv_ne_zero ha) n (a • X) B
  rwa [inv_smul_smul₀ ha, norm_inv, le_inv_mul_iff₀ (norm_pos_iff.mpr ha)] at h

theorem maxError_smul {a : F} (ha : a ≠ 0) (n : ℕ) (X : Arr F m) :
    maxError n (a • X) = ‖a‖ * maxError n X := by
  have hc (S) : cutError n (a • X) S = ‖a‖ * cutError n X S := rankDistance_smul ha n X {S}
  obtain ⟨S,hS⟩ := maxError_eq_cutError n (a • X)
  obtain ⟨T,hT⟩ := maxError_eq_cutError n X
  apply le_antisymm
  · rw [hS,hc]
    exact mul_le_mul_of_nonneg_left (cutError_le_maxError _ _ _) (norm_nonneg _)
  rw [hT,← hc]
  exact cutError_le_maxError _ _ _

/-- Remove the unit assumption without changing the field or the constants. -/
theorem MetricClaim.homogeneous (hc : MetricClaim F n N C)
    (hd : 2 ≤ d) (hm : ∀ i, 0 < m i) {X : Arr F m} (hx : X ≠ 0) :
    jointError n X ≤ C * Real.sqrt d * maxError n X ^ (1 / (N : ℝ)) *
      Real.sqrt (sqF X) ^ (1 - 1 / (N : ℝ)) := by
  let t := Real.sqrt (sqF X)
  have ht : 0 < t := Real.sqrt_pos.mpr
    (lt_of_le_of_ne (sqF_nonneg _) (Ne.symm (mt (sqF_eq_zero _).mp hx)))
  have ht2 : t^2 = sqF X := Real.sq_sqrt (sqF_nonneg _)
  let a : F := (t : F)⁻¹
  have ha : ‖a‖ = t⁻¹ := by dsimp only [a]; rw [norm_inv, RCLike.norm_ofReal, abs_of_pos ht]
  have hne : a ≠ 0 := norm_pos_iff.mp (by rw [ha]; exact inv_pos.mpr ht)
  have hu : sqF (a • X) = 1 := by
    rw [sqF_smul, ha, ← ht2, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ht.ne')]
  have h := hc d hd m hm _ hu
  have hj : jointError n (a • X) = ‖a‖ * jointError n X := rankDistance_smul hne n X _
  rw [hj,maxError_smul hne,ha,inv_mul_le_iff₀ ht,
    Real.mul_rpow (inv_nonneg.mpr ht.le) (maxError_nonneg _ _),Real.inv_rpow ht.le] at h
  apply h.trans_eq
  rw [Real.rpow_sub ht, Real.rpow_one]
  ring

/-- A smaller dimension exponent and the matching error exponent
are available for every interpolation parameter in (0,1]. -/
theorem MetricClaim.interpolate (hc : MetricClaim F n N C) (hC : 0 < C)
    (hd : 2 ≤ d) (hm : ∀ i, 0 < m i) {X : Arr F m} (hx : sqF X = 1)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    jointError n X ≤ C^t * (d : ℝ)^(t/2) * maxError n X ^ (t / (N : ℝ)) := by
  have hu : jointError n X ≤ 1 := by simpa [hx] using jointError_le_norm n X
  have h₁ : jointError n X ≤ jointError n X ^ t := by
    rcases (jointError_nonneg n X).eq_or_lt with h|h
    · rw [← h,Real.zero_rpow ht.ne']
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge h hu ht₁)
  apply (h₁.trans (Real.rpow_le_rpow (jointError_nonneg n X) (hc d hd m hm X hx) ht.le)).trans_eq
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (maxError_nonneg _ _) _),
    Real.mul_rpow hC.le (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_mul (maxError_nonneg _ _), show 1 / 2 * t = t / 2 by ring,
    show 1 / (N : ℝ) * t = t / (N : ℝ) by ring]

end SimApprox
end
end

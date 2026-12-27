module

public import SimApprox.MetricClaim

/-! # Corollary 8.1 as an equivalence with the main theorem -/

@[expose] public section
noncomputable section
namespace SimApprox

variable {F : Type} [RCLike F] {n N p : ℕ} {K C : ℝ}

/-- An upper bound for all the small sides suffices. One may take ε
to be the maximum of their errors. -/
def LocalClaim (F : Type) [RCLike F] (n N : ℕ) (C : ℝ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (m : Fin d → ℕ), (∀ i, 0 < m i) →
    ∀ X : Arr F m, sqF X = 1 → ∀ ε : ℝ, 0 ≤ ε →
    (∀ S, S.card ≤ n → cutError n X S ≤ ε) →
    jointError n X ≤ C * Real.sqrt d * ε ^ (1 / (N : ℝ))

theorem LocalClaim.metric (h : LocalClaim F n N C) : MetricClaim F n N C :=
  fun d hd m hm X hX => h d hd m hm X hX _ (maxError_nonneg _ _)
    (fun S _ => cutError_le_maxError _ _ S)

theorem FieldClaim.local_bound (h : FieldClaim F n N K) (hN : 1 ≤ N) (hC : 0 < C)
    (he : C^(2*(N+p)) = K)
    (hp : ∀ {d : ℕ}, 1 ≤ d → ∀ {m : Fin d → ℕ} (X : Arr F m) (η : ℝ),
      0 ≤ η → (∀ S, S.card ≤ n → CutBudget n X S η) → Cutwise n X ((d : ℝ)^p * η)) :
    LocalClaim F n (N+p) C := by
  intro d hd m hm X hX ε hε hs
  have hb := hp (by omega : 1 ≤ d) X _ (sq_nonneg ε)
    (fun S hS => cutBudget_iff.mpr (pow_le_pow_left₀ (cutError_nonneg n X S) (hs S hS) 2))
  obtain ⟨Y,hY,hy⟩ := h.local_of_cutwise hd hm hX (sq_nonneg ε) hb
  rw [metric_bound_iff (by omega) hC X hε,he]
  exact (pow_le_pow_left₀ (sq_nonneg _) (jointError_sq_le X hY) _).trans hy

/-- The exponent change and the resulting constant are common to the two fields. -/
theorem simultaneous_iff_local (hn : 1 ≤ n) :
    (∃ (N : ℕ) (K : ℝ), 1 ≤ N ∧ 0 < K ∧ FieldClaim ℝ n N K ∧ FieldClaim ℂ n N K) ↔
    (∃ (N : ℕ) (C : ℝ), 1 ≤ N ∧ 0 < C ∧ LocalClaim ℝ n N C ∧ LocalClaim ℂ n N C) := by
  constructor
  · rintro ⟨N,K,hN,hK,hr,hc⟩
    obtain ⟨p,hpr,hpc⟩ := small_sides n hn
    let C := K ^ (((2*(N+p) : ℕ) : ℝ)⁻¹)
    have hC : 0 < C := Real.rpow_pos_of_pos hK _
    have he : C^(2*(N+p)) = K := Real.rpow_inv_natCast_pow hK.le (by omega)
    exact ⟨N+p,C,by omega,hC,hr.local_bound hN hC he hpr,hc.local_bound hN hC he hpc⟩
  rintro ⟨N,C,hN,hC,hr,hc⟩
  exact (simultaneous_iff_metric n).mpr ⟨N,C,hN,hC,hr.metric,hc.metric⟩

end SimApprox
end
end

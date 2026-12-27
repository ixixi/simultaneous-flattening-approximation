module

public import SimApprox

/-- A common pair of constants for real and complex tensors, for each rank cap. -/
public theorem SimApprox.simultaneous_approximation (n : ℕ) (hn : 1 ≤ n) :
    ∃ (N : ℕ) (K : ℝ), 1 ≤ N ∧ 0 < K ∧
      SimApprox.FieldClaim ℝ n N K ∧ SimApprox.FieldClaim ℂ n N K := by
  exact SimApprox.main_real_complex n hn

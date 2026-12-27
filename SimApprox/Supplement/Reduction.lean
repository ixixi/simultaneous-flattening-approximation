module

public import SimApprox.Supplement.CapTensor
public import SimApprox.Supplement.Spectra
public import SimApprox.Supplement.Tests

/-! # The remaining entropy hypothesis for the logarithmic tests

The singular values here come from one array Y. The rank, norm and
tail conditions used in the entropy estimate all follow from capping.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Real

variable {F : Type} [RCLike F] {n N : ℕ} {K : ℝ}

/-- Strong subadditivity on the reduced states of a pure array.
The probability vectors are squares of normalized singular values. -/
def StrongSubadditivity (F : Type) [RCLike F] : Prop :=
  ∀ {d R : ℕ}, 1 ≤ R → ∀ Y : Arr F (fun _ : Fin d => R), 0 < sqF Y →
    ∀ A B : Finset (Fin d),
      let H := fun S => spectralEntropy (cutSpectrum Y S) (Real.sqrt (sqF Y))
      H (A ∪ B) + H (A ∩ B) ≤ H A + H B

theorem StrongSubadditivity.testInputs (h : StrongSubadditivity F) (hn : 1 ≤ n) :
    TestInputs F n := by
  constructor
  intro d _ W S _ _ ht
  have hR : 1 ≤ testDimension n d :=
    (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))).trans (testDimension_ge d hn)
  obtain ⟨Y,e,he,hZ,hcut⟩ := cap_tensor W S n
  obtain ⟨hcap,htop⟩ := cutSpectrum_capped hR W S ht Y e he
  have hz := ht.trans_le hZ
  refine ⟨Real.sqrt (sqF Y),singularValue (flat S W) n,cutSpectrum Y,hz,hZ,
    cutSpectrum_nonneg Y _,?_,cutSpectrum_empty hR Y,
    h hR Y (Real.sqrt_pos.mp hz),hcap,htop,?_⟩
  · intro B
    rw [Real.sq_sqrt (sqF_nonneg _)]
    exact cutSpectrum_mass hR Y B
  intro B hb
  obtain ⟨t,hc,he'⟩ := cutSpectrum_tail_set hR Y B n
  exact ⟨t,hc,he'.trans_le (pow_le_pow_left₀ (cutError_nonneg n Y B) (hcut B hb) 2)⟩

/-- The linear test bound needs only strong subadditivity. -/
theorem tests_of_entropy (n : ℕ) (hn : 1 ≤ n)
    (hr : StrongSubadditivity ℝ) (hc : StrongSubadditivity ℂ) :
    ∃ (A : ℝ) (b : ℕ), 0 < A ∧ 0 < b ∧ ∀ d : ℕ, 2 ≤ d →
      ∃ C : Fin (testLength n d) → Finset (Fin d),
        (testLength n d : ℝ) ≤ A * log (2 * d) ∧ testCondition n (testTheta n) C ∧
        TestMax ℝ n b C ∧ TestMax ℂ n b C :=
  test_max_error n hn (hr.testInputs hn) (hc.testInputs hn)

/-- Adding the main theorem gives the joint bound with the same list. -/
theorem joint_tests_of_entropy (n : ℕ) (hn : 1 ≤ n)
    (hr : StrongSubadditivity ℝ) (hc : StrongSubadditivity ℂ)
    (hN : 1 ≤ N) (hK : 0 < K) (mr : MetricClaim ℝ n N K) (mc : MetricClaim ℂ n N K) :
    ∃ (A : ℝ) (b : ℕ) (D : ℝ),
      0 < A ∧ 0 < b ∧ 0 < D ∧ 0 < testExponent N b ∧
      ∀ d : ℕ, 2 ≤ d → ∃ C : Fin (testLength n d) → Finset (Fin d),
        (testLength n d : ℝ) ≤ A * log (2 * d) ∧ testCondition n (testTheta n) C ∧
        TestMax ℝ n b C ∧ TestMax ℂ n b C ∧
        TestJoint ℝ n D (testExponent N b) C ∧ TestJoint ℂ n D (testExponent N b) C :=
  test_simultaneous n hn (hr.testInputs hn) (hc.testInputs hn) hN hK mr mc

end SimApprox
end
end

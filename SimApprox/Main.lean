module

public import SimApprox.Finish.Assemble
public import SimApprox.LocalTests
public import SimApprox.Entropy.Regroup
public import SimApprox.Supplement.Distinct

/-! # Simultaneous approximation and its testing consequences -/

@[expose] public section
noncomputable section
namespace SimApprox
open Products Real

/-- Close the remaining case of the sequential criterion over the base field. -/
theorem reference_claim {F : Type} [RCLike F] (f : ScalarView F) (n : ℕ) :
    ReferenceClaim F n := by
  intro ρ hρ d _ hd r hr hn a δ hδ hs X href hcut
  have hr' : 0 < r := Nat.zero_lt_of_lt hr
  let a₀ : Fin n := ⟨0,hr'.trans_le hn⟩
  obtain ⟨φ,hφ,c,_,R,ε,_,_,Y,l,D,p,coef,B,η,T,_,he,_,_,_,_,hk,hB,hη,hg,⟨b,hb⟩,hm,hc⟩ :=
    reference_repeated_spans hρ hr' a₀ a hδ hs X href hcut
  let w : (j : ℕ) → PivotStage (X (φ j)) a₀ r l := fun j =>
    ⟨_,c,R j,ε j,B j,η j,Y j,D j,p j,coef j,(hg j).1,(hg j).2.1,(hg j).2.2⟩
  have hw (j i) : (w j).raw f b i = (T j i).map f.map := by
    rw [hb]
    rfl
  have ht (i x y) : Moderate (ρ ∘ φ) (fun j => ‖(w j).raw f b i x y‖) := by
    simp only [hw,Matrix.map_apply,f.norm]
    exact hm i x y
  have hz (i k x y) : Small (ρ ∘ φ) (fun j =>
      ‖((w j).raw f b i * (w j).raw f b k - (w j).raw f b k * (w j).raw f b i) x y‖) := by
    simp only [hw,f.comm_error]
    exact hc i k x y
  obtain ⟨ψ,hψ,V,hv,hV⟩ := assemble_pivots (X := fun j => X (φ j)) (d := d ∘ φ)
    f (hρ.subseq hφ) hr' hn hk (hd.subseq hφ) (hs.subseq hφ) (fun j => hcut (φ j))
    w b he hB hη ht hz
  exact ⟨φ ∘ ψ,hφ.comp hψ,V,hv,hV⟩

/-- Theorem 1.1, equation (2). All formats and both fields use the same constants. -/
theorem main_real_complex (n : ℕ) (hn : 1 ≤ n) :
    ∃ (N : ℕ) (K : ℝ), 1 ≤ N ∧ 0 < K ∧ FieldClaim ℝ n N K ∧ FieldClaim ℂ n N K :=
  simultaneous_of_reference hn (reference_claim ScalarView.realView n)
    (reference_claim ScalarView.complexView n)

/-- The distance formulation of Theorem 1.1. -/
theorem main_metric (n : ℕ) (hn : 1 ≤ n) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ N ∧ 0 < C ∧ MetricClaim ℝ n N C ∧ MetricClaim ℂ n N C :=
  (simultaneous_iff_metric n).mp (main_real_complex n hn)

/-- Corollary 8.1. -/
theorem main_local (n : ℕ) (hn : 1 ≤ n) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ N ∧ 0 < C ∧ LocalClaim ℝ n N C ∧ LocalClaim ℂ n N C :=
  (simultaneous_iff_local hn).mp (main_real_complex n hn)

/-- Theorem S1.1. The same list and constants work for both scalar fields. -/
theorem main_tests (n : ℕ) (hn : 1 ≤ n) :
    ∃ (A : ℝ) (b : ℕ) (D : ℝ) (t : ℝ),
      0 < A ∧ 0 < b ∧ 0 < D ∧ 0 < t ∧
      ∀ d : ℕ, 2 ≤ d → ∃ C : Fin (testLength n d) → Finset (Fin d),
        (testLength n d : ℝ) ≤ A * log (2 * d) ∧ testCondition n (testTheta n) C ∧
        TestMax ℝ n b C ∧ TestMax ℂ n b C ∧
        TestJoint ℝ n D t C ∧ TestJoint ℂ n D t C := by
  obtain ⟨N,K,hN,hK,hr,hc⟩ := main_metric n hn
  obtain ⟨A,b,D,hA,hb,hD,ht,h⟩ := joint_tests_of_entropy n hn
    (cut_strong_subadditivity ℝ) (cut_strong_subadditivity ℂ) hN hK hr hc
  exact ⟨A,b,D,testExponent N b,hA,hb,hD,ht,h⟩

/-- Theorem S1.1 after dropping repeated, complementary and trivial tests. -/
theorem main_distinct_tests (n : ℕ) (hn : 1 ≤ n) :
    ∃ (A : ℝ) (b : ℕ) (B t : ℝ), 0 < A ∧ 0 < b ∧ 0 < B ∧ 0 < t ∧
      ∀ d : ℕ, 2 ≤ d → ∃ (k : ℕ) (D : Fin k → Finset (Fin d)),
        (k : ℝ) ≤ A * Real.log (2 * d) ∧ DistinctTests D ∧ TestMax ℝ n b D ∧ TestMax ℂ n b D ∧
        TestJoint ℝ n B t D ∧ TestJoint ℂ n B t D := by
  obtain ⟨N,K,hN,hK,mr,mc⟩ := main_metric n hn
  obtain ⟨A,b,B,hA,hb,hB,ht,h⟩ := distinct_joint_tests n hn hN hK mr mc
  exact ⟨A,b,B,testExponent N b,hA,hb,hB,ht,h⟩

end SimApprox
end
end

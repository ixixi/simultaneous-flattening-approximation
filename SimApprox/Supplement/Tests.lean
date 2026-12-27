module

public import SimApprox.Supplement.CapIntersection
public import SimApprox.MetricClaim

/-! # From test errors to all cuts (Supplement, Theorem S1.1)

TestInputs records the spectral data and entropy inequality. The test list
and its polynomial exponent are shared by the two fields. Interpolation
produces the exponent 1/(N+2b) in the simultaneous estimate.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Finset Real

variable {F : Type} [RCLike F] {d n m N b : ℕ} {a : Fin d → ℕ} {K ε : ℝ}

/-- Maximum over tested positions, with value zero for an empty list. -/
def testError (n : ℕ) (X : Arr F a) (C : Fin m → Finset (Fin d)) : ℝ :=
  (insert 0 (univ.image fun j => cutError n X (C j))).max' (insert_nonempty _ _)

theorem testError_nonneg (n : ℕ) (X : Arr F a) (C : Fin m → Finset (Fin d)) :
    0 ≤ testError n X C := le_max' _ _ (mem_insert_self _ _)

theorem cutError_le_testError (n : ℕ) (X : Arr F a) (C : Fin m → Finset (Fin d))
    (j : Fin m) : cutError n X (C j) ≤ testError n X C :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (fun k => cutError n X (C k)) (mem_univ j)))

theorem testError_le_iff (n : ℕ) (X : Arr F a) (C : Fin m → Finset (Fin d))
    (hε : 0 ≤ ε) : testError n X C ≤ ε ↔ ∀ j, cutError n X (C j) ≤ ε := by
  refine ⟨fun h j => (cutError_le_testError n X C j).trans h,fun h => ?_⟩
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with rfl|hy
  · exact hε
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact h j

/-- Data required from capping a positive tail after compression. The array
q records the singular values on each cut before division by the norm Z.
The entropy inequality for these values is strong subadditivity. -/
def CappedSpectra (n : ℕ) (W : Arr F (fun _ : Fin d => testDimension n d))
    (S : Finset (Fin d)) : Prop :=
  ∃ (Z s : ℝ) (q : Finset (Fin d) → Fin ((testDimension n d)^d) → ℝ),
    0 < Z ∧ cutError n W S ≤ Z ∧
    (∀ i, 0 ≤ q Sᶜ i) ∧
    (∀ B, ∑ i, q B i ^ 2 = Z ^ 2) ∧
    (∃ i, q ∅ i = Z) ∧
    (∀ A B, spectralEntropy (q (A ∪ B)) Z + spectralEntropy (q (A ∩ B)) Z ≤
      spectralEntropy (q A) Z + spectralEntropy (q B) Z) ∧
    (∀ i, q Sᶜ i ≤ s) ∧
    (∃ t : Finset _, n + 1 ≤ t.card ∧ ∀ i ∈ t, q Sᶜ i = s) ∧
    ∀ B, S ⊆ B → ∃ t : Finset _, t.card ≤ n ∧ ∑ i ∈ tᶜ, q Bᶜ i ^ 2 ≤ cutError n W B ^ 2

/-- Tensor hypotheses used by the testing argument. The spectral data are
needed only on the compressed coordinates and for a strictly positive tail. -/
structure TestInputs (F : Type) [RCLike F] (n : ℕ) : Prop where
  spectra : ∀ {d : ℕ}, 2 ≤ d → ∀ (W : Arr F (fun _ : Fin d => testDimension n d))
    (S : Finset (Fin d)), 1 ≤ S.card → S.card ≤ n → 0 < cutError n W S → CappedSpectra n W S

/-- The explicit linear bound for small cuts at the end of Section S3. -/
theorem TestInputs.smallSide (h : TestInputs F n) (hn : 1 ≤ n) (hd : 2 ≤ d)
    {C : Fin (testLength n d) → Finset (Fin d)} (hC : testCondition n (testTheta n) C)
    (X : Arr F a) (S : Finset (Fin d)) (hsn : S.card ≤ n) :
    cutError n X S ≤ testCoefficient n d * testError n X C := by
  have hε := testError_nonneg n X C
  by_cases hs : 1 ≤ S.card
  · obtain ⟨W,hw,he⟩ := hC.compress hn (cap_intersection X) hε (cutError_le_testError n X C)
    rcases (cutError_nonneg n W S).eq_or_lt with hzero|hpos
    · apply testCoefficient_zeroTail hn hε
      simpa only [← hzero,add_zero] using he n S
    obtain ⟨Z,s,q,hZ,hW,hq,hmass,hatom,hsub,hcap,htop,htail⟩ :=
      h.spectra hd W S hs hsn hpos
    have hE := (he n S).trans (add_le_add_right hW _)
    refine hC.smallSide_le hn hs hsn (Fintype.card_fin _).le hε hZ hE
      q hq hmass hatom hsub hcap htop ?_
    intro j hj
    obtain ⟨t,ht,hq'⟩ := htail (C j) hj
    exact ⟨t,ht,hq'.trans (pow_le_pow_left₀ (cutError_nonneg _ _ _)
      ((hw n (C j)).trans (cutError_le_testError n X C j)) 2)⟩
  have hzero := card_eq_zero.mp (show S.card = 0 by omega)
  rw [hzero,cutError_empty X hn]
  exact mul_nonneg (testCoefficient_nonneg d hn) hε


/-- Uniform control of the largest cut error by a fixed list in one field. -/
def TestMax (F : Type) [RCLike F] (n b : ℕ) (C : Fin m → Finset (Fin d)) : Prop :=
  ∀ {a : Fin d → ℕ} (X : Arr F a), maxError n X ≤ (d : ℝ)^b * testError n X C

private theorem TestInputs.max_of_small (h : TestInputs F n) (hn : 1 ≤ n)
    (hd : 2 ≤ d) {C : Fin (testLength n d) → Finset (Fin d)}
    (hT : testCondition n (testTheta n) C) {k p : ℕ} (hk : testCoefficient n d ≤ (d : ℝ)^k)
    (hsmall : ∀ {a : Fin d → ℕ} (X : Arr F a) (ε : ℝ), 0 ≤ ε →
      (∀ S, S.card ≤ n → cutError n X S ≤ ε) → maxError n X ≤ (d : ℝ)^p * ε) :
    TestMax F n (p+k) C := by
  intro a X
  have hε := testError_nonneg n X C
  have h₀ := mul_nonneg (testCoefficient_nonneg d hn) hε
  have hu := hsmall X _ h₀ (h.smallSide hn hd hT X)
  rw [pow_add,mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hε)
    (by positivity))

/-- The first estimate of Theorem S1.1, with the constant absorbed into b.
The same test positions and exponent work in both scalar fields. -/
theorem test_max_error (n : ℕ) (hn : 1 ≤ n) (hr : TestInputs ℝ n) (hc : TestInputs ℂ n) :
    ∃ (A : ℝ) (b : ℕ), 0 < A ∧ 0 < b ∧ ∀ d : ℕ, 2 ≤ d →
      ∃ C : Fin (testLength n d) → Finset (Fin d),
        (testLength n d : ℝ) ≤ A * log (2 * d) ∧ testCondition n (testTheta n) C ∧
        TestMax ℝ n b C ∧ TestMax ℂ n b C := by
  obtain ⟨A,hA,hL⟩ := testLength_log n hn
  obtain ⟨k,hk⟩ := testCoefficient_poly n hn
  obtain ⟨p,hp,hR,hC⟩ := small_sides_distance n hn
  refine ⟨A,p+k,hA,by omega,?_⟩
  intro d hd
  obtain ⟨T,hT⟩ := test_list n d hn hd
  have hd' : 1 ≤ d := by omega
  exact ⟨T,hL d hd,hT,hr.max_of_small hn hd hT (hk d hd) (hR hd'),
    hc.max_of_small hn hd hT (hk d hd) (hC hd')⟩

/-- Parameter of the interpolation step. -/
def testInterpolation (N b : ℕ) : ℝ := (N : ℝ) / ((N : ℝ) + 2 * b)

/-- Hölder exponent in Theorem S1.1. -/
def testExponent (N b : ℕ) : ℝ := 1 / ((N : ℝ) + 2 * b)

theorem testExponent_pos (hN : 1 ≤ N) (b : ℕ) : 0 < testExponent N b := by
  unfold testExponent
  positivity

/-- Apply the simultaneous estimate at the interpolated exponent to remove
the additional power of d coming from the tests. -/
theorem MetricClaim.of_tests (h : MetricClaim F n N K) (hN : 1 ≤ N) (hK : 0 < K)
    (hd : 2 ≤ d) (ha : ∀ i, 0 < a i) {X : Arr F a} (hx : sqF X = 1)
    (hε : 0 ≤ ε) (hmax : maxError n X ≤ (d : ℝ)^b * ε) :
    jointError n X ≤ K ^ testInterpolation N b * √(d : ℝ) * ε ^ testExponent N b := by
  let t := testInterpolation N b
  let α := testExponent N b
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hden : 0 < (N : ℝ) + 2 * b := by positivity
  have ht : 0 < t := div_pos hN' hden
  have ht' : t ≤ 1 := (div_le_one hden).mpr (le_add_of_nonneg_right (by positivity))
  have htα : t / N = α := by
    unfold t α testInterpolation testExponent
    field_simp
  have hpow : t / 2 + b * α = 1 / 2 := by
    unfold t α testInterpolation testExponent
    field_simp
  have hi := h.interpolate hK hd ha hx ht ht'
  rw [htα] at hi
  have hu := Real.rpow_le_rpow (maxError_nonneg n X) hmax (testExponent_pos hN b).le
  have he : K ^ t * (d : ℝ)^(t/2) * ((d : ℝ)^b * ε)^α =
      K ^ t * √(d : ℝ) * ε ^ α := by
    rw [Real.mul_rpow (by positivity) hε,← Real.rpow_natCast_mul hd'.le,
      ← mul_assoc, mul_assoc (K ^ t), ← Real.rpow_add hd',hpow,Real.sqrt_eq_rpow]
  exact hi.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq he)

/-- A test family satisfying (F) has an actual maximizing position. -/
theorem testCondition.testError_attained (hn : 1 ≤ n) (hd : 1 ≤ d)
    {C : Fin m → Finset (Fin d)} (hC : testCondition n (testTheta n) C)
    (X : Arr F a) : ∃ j, testError n X C = cutError n X (C j) := by
  let i : Fin d := ⟨0,hd⟩
  have hc := (hC {i} (by simp) (by simpa using hn)).1
  obtain ⟨j,_⟩ := card_pos.mp hc
  have hm : testError n X C ∈ insert 0 (univ.image fun k => cutError n X (C k)) :=
    max'_mem _ _
  rcases mem_insert.mp hm with he|he
  · exact ⟨j,le_antisymm (he.trans_le (cutError_nonneg _ _ _)) (cutError_le_testError _ _ _ _)⟩
  obtain ⟨k,_,hk⟩ := mem_image.mp he
  exact ⟨k,hk.symm⟩

/-- Simultaneous approximation on the unit sphere from the same fixed list. -/
def TestJoint (F : Type) [RCLike F] (n : ℕ) (D α : ℝ) (C : Fin m → Finset (Fin d)) : Prop :=
  ∀ {a : Fin d → ℕ}, (∀ i, 0 < a i) → ∀ X : Arr F a, sqF X = 1 →
    jointError n X ≤ D * √(d : ℝ) * testError n X C ^ α

theorem TestMax.joint {C : Fin m → Finset (Fin d)} (h : TestMax F n b C)
    (hd : 2 ≤ d) (hN : 1 ≤ N) (hK : 0 < K) (hc : MetricClaim F n N K) :
    TestJoint F n (K ^ testInterpolation N b) (testExponent N b) C := by
  intro a ha X hx
  exact hc.of_tests hN hK hd ha hx (testError_nonneg n X C) (h X)

/-- Theorem S1.1 from the tensor inputs and the main metric estimate.
The constants and test list are chosen before the field and local dimensions.
The first bound has constant 1, the second uses D = K^(N/(N+2b)). -/
theorem test_simultaneous (n : ℕ) (hn : 1 ≤ n) (hr : TestInputs ℝ n) (hc : TestInputs ℂ n)
    (hN : 1 ≤ N) (hK : 0 < K) (mr : MetricClaim ℝ n N K) (mc : MetricClaim ℂ n N K) :
    ∃ (A : ℝ) (b : ℕ) (D : ℝ),
      0 < A ∧ 0 < b ∧ 0 < D ∧ 0 < testExponent N b ∧
      ∀ d : ℕ, 2 ≤ d → ∃ C : Fin (testLength n d) → Finset (Fin d),
        (testLength n d : ℝ) ≤ A * log (2 * d) ∧ testCondition n (testTheta n) C ∧
        TestMax ℝ n b C ∧ TestMax ℂ n b C ∧
        TestJoint ℝ n D (testExponent N b) C ∧ TestJoint ℂ n D (testExponent N b) C := by
  obtain ⟨A,b,hA,hb,h⟩ := test_max_error n hn hr hc
  refine ⟨A,b,K ^ testInterpolation N b,hA,hb,rpow_pos_of_pos hK _,testExponent_pos hN b,?_⟩
  intro d hd
  obtain ⟨C,hL,hC,hR,hZ⟩ := h d hd
  exact ⟨C,hL,hC,hR,hZ,hR.joint hd hN hK mr,hZ.joint hd hN hK mc⟩

end SimApprox
end
end

module

public import SimApprox.Supplement.Entropy
public import SimApprox.Distance
public import SimApprox.Extract.Bounded

/-! # Intersection and compression of the tested cuts (Supplement, Section S2)

The intersection inequality used here is proved in CapIntersection.
We iterate it over the positions containing a specified axis. A product
projection then controls all cut errors and the compressed tensor can be
written with the same local dimension on each axis.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Finset Matrix

variable {d m n : ℕ} {C : Fin m → Finset (Fin d)}

/-- Intersection of the sides at positions J, starting at the full set. -/
def testMeet (C : Fin m → Finset (Fin d)) (J : Finset (Fin m)) : Finset (Fin d) :=
  univ.filter fun i => ∀ j ∈ J, i ∈ C j

theorem testMeet_empty (C : Fin m → Finset (Fin d)) : testMeet C ∅ = univ := by
  simp [testMeet]

theorem testMeet_insert (C : Fin m → Finset (Fin d)) (J : Finset (Fin m)) (j : Fin m) :
    testMeet C (insert j J) = testMeet C J ∩ C j := by
  ext i
  simp [testMeet,and_comm]

/-- Under (F), intersecting all selected sides containing i singles out i. -/
theorem testCondition.testMeet_singleton {θ : ℝ} (hn : 1 ≤ n)
    (hC : testCondition n θ C) (hθ : θ < 1) (i : Fin d) :
    testMeet C (univ.filter fun j => i ∈ C j) = {i} := by
  obtain ⟨hpos,hc⟩ := hC {i} (by simp) (by simpa using hn)
  ext a
  simp only [testMeet,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · intro ha
    by_contra hne
    have he : testCount C (insert a {i}) = testCount C {i} := by
      unfold testCount
      congr 1
      ext j
      simp only [mem_filter,mem_univ,true_and,insert_subset_iff,singleton_subset_iff]
      exact ⟨And.right,fun h => ⟨ha j h,h⟩⟩
    have h := hc a (by simpa using hne)
    rw [he] at h
    have hpos' : 0 < (testCount C {i} : ℝ) := by exact_mod_cast hpos
    exact (mul_lt_of_lt_one_left hpos' hθ).not_ge h
  rintro rfl j hj
  exact hj

variable {F : Type} [RCLike F] {b : Fin d → ℕ} {X : Arr F b} {ε : ℝ}

/-- The single intersection inequality of Lemma S2.1 for the given tensor. -/
def IntersectionBound (X : Arr F b) : Prop :=
  ∀ (A B : Finset (Fin d)) (u v : ℕ), 1 ≤ u → 1 ≤ v →
    cutError (4*u*v^2) X (A ∩ B) ≤ 2 * (cutError u X A + cutError v X B)

theorem cutError_antitone (X : Arr F b) (S : Finset (Fin d)) :
    Antitone (fun k => cutError k X S) := by
  intro k l h
  apply le_of_sq_le_sq _ (cutError_nonneg k X S)
  apply cutBudget_iff.mp
  obtain ⟨Y,hr,he⟩ := (cutBudget_iff (n := k) (X := X) (S := S)).mpr le_rfl
  exact ⟨Y,hr.trans h,he⟩

theorem cutError_univ (X : Arr F b) (hn : 1 ≤ n) : cutError n X univ = 0 := by
  apply le_antisymm _ (cutError_nonneg _ _ _)
  apply le_of_sq_le_sq _ le_rfl
  exact cutBudget_iff.mp ⟨X,(rank_flat_univ X).trans hn,by simp [sqF]⟩

theorem cutError_empty (X : Arr F b) (hn : 1 ≤ n) : cutError n X ∅ = 0 := by
  apply le_antisymm _ (cutError_nonneg _ _ _)
  apply le_of_sq_le_sq _ le_rfl
  exact cutBudget_iff.mp ⟨X,(rank_flat_empty X).trans hn,by simp [sqF]⟩

/-- After j intersections the rank budget is (4n²)^j and the additive
cost is at most 2(2^j − 1)ε. Positions may repeat the same marked side. -/
theorem IntersectionBound.iterate (hstep : IntersectionBound X) (hn : 1 ≤ n)
    (htest : ∀ j, cutError n X (C j) ≤ ε) (J : Finset (Fin m)) :
    cutError ((4*n^2)^J.card) X (testMeet C J) ≤ 2 * (2^J.card - 1) * ε := by
  induction J using Finset.induction_on with
  | empty => simp [testMeet_empty,cutError_univ X (n := 1) le_rfl]
  | @insert j J hj ih =>
    have h₁ : 1 ≤ 4*n^2 := by
      have := one_le_pow₀ (n := 2) hn
      omega
    have h := hstep (testMeet C J) (C j) ((4*n^2)^J.card) n (one_le_pow₀ h₁) hn
    have hpow : (4*n^2)^(J.card+1) = 4 * (4*n^2)^J.card * n^2 := by
      rw [pow_succ]
      ring
    rw [testMeet_insert,card_insert_of_notMem hj,hpow,pow_succ (2 : ℝ) J.card]
    exact h.trans (by linarith only [ih,htest j])


variable {C : Fin (testLength n d) → Finset (Fin d)}

/-- Padding the recurrence to the full list length gives the uniform rank R. -/
theorem testCondition.singleton_error (hn : 1 ≤ n) (hC : testCondition n (testTheta n) C)
    (hstep : IntersectionBound X) (hε : 0 ≤ ε) (htest : ∀ j, cutError n X (C j) ≤ ε)
    (i : Fin d) :
    cutError (testDimension n d) X {i} ≤ 2 * (2^testLength n d - 1) * ε := by
  let J := univ.filter fun j => i ∈ C j
  have hJ : J.card ≤ testLength n d := (card_le_univ J).trans_eq (Fintype.card_fin _)
  have hmeet : testMeet C J = {i} := hC.testMeet_singleton hn
    (lt_of_le_of_lt (testTheta_bounds hn).2 (by norm_num)) i
  have h := hstep.iterate hn htest J
  rw [hmeet] at h
  have hr : (4*n^2)^J.card ≤ testDimension n d := by
    apply pow_le_pow_right₀ _ hJ
    have := one_le_pow₀ (n := 2) hn
    omega
  refine ((cutError_antitone X {i} hr).trans h).trans ?_
  apply mul_le_mul_of_nonneg_right _ hε
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hJ) le_rfl)
    (by norm_num)

/-- A contraction that is a product of local maps preserves every error budget. -/
theorem cutError_mapAxes_le {a : Fin d → ℕ}
    (A : (i : Fin d) → Matrix (Fin (a i)) (Fin (b i)) F)
    (hA : ∀ U V : Arr F b, sqF (mapAxes A U - mapAxes A V) ≤ sqF (U - V))
    (X : Arr F b) (k : ℕ) (S : Finset (Fin d)) :
    cutError k (mapAxes A X) S ≤ cutError k X S := by
  apply le_of_sq_le_sq _ (cutError_nonneg _ _ _)
  obtain ⟨Z,hZ,he⟩ := (cutBudget_iff (n := k) (X := X) (S := S)).mpr le_rfl
  exact cutBudget_iff.mp ⟨mapAxes A Z,(rank_flat_mapAxes A S Z).trans hZ,(hA X Z).trans he⟩

/-- Project all axes at once, adding their squared costs. The projected
tensor retains the cutwise comparisons for every rank and every cut. -/
theorem testCondition.project (hn : 1 ≤ n) (hC : testCondition n (testTheta n) C)
    (hstep : IntersectionBound X) (hε : 0 ≤ ε) (htest : ∀ j, cutError n X (C j) ≤ ε) :
    ∃ X₀ : Arr F b, (∀ i, (flat {i} X₀).rank ≤ testDimension n d) ∧
      √(sqF (X - X₀)) ≤ 2^(testLength n d + 1) * √(d : ℝ) * ε ∧
      ∀ k S, cutError k X₀ S ≤ cutError k X S := by
  let L : ℝ := 2 * (2^testLength n d - 1) * ε
  have h (i : Fin d) : CutBudget (testDimension n d) X {i} (L^2) :=
    cutBudget_iff.mpr (pow_le_pow_left₀ (cutError_nonneg _ _ _)
      (hC.singleton_error hn hstep hε htest i) 2)
  obtain ⟨A,ha,he,hA⟩ := project_axes_contractive (X := X) (n := testDimension n d)
    (fun _ => L^2) h univ
  refine ⟨mapAxes A X,?_,?_,cutError_mapAxes_le A hA X⟩
  · intro i
    rw [flat_mapAxes]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans
      ((rank_singleton_blockMap A i).trans (ha i (mem_univ _))))
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))) hε
  have hcost : sqF (X - mapAxes A X) ≤ (d : ℝ) * L^2 := by simpa using he
  apply (Real.sqrt_le_sqrt hcost).trans
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hL, pow_succ]
  unfold L
  linarith only [mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hε]

/-- Isometries on the product array preserve each individual cut distance. -/
theorem cutError_mapAxes_frame {a : Fin d → ℕ}
    (D : (i : Fin d) → Matrix (Fin (a i)) (Fin (b i)) F)
    (hD : (rowMap D)ᴴ * rowMap D = 1)
    (X : Arr F b) (k : ℕ) (S : Finset (Fin d)) :
    cutError k (mapAxes D X) S = cutError k X S := by
  apply le_antisymm (cutError_mapAxes_le D (fun U V => (sqF_mapAxes_frame D hD U V).le) X k S)
  have h := cutError_mapAxes_le (fun i => (D i)ᴴ) (sqF_mapAxes_adjoint D hD) (mapAxes D X) k S
  rwa [mapAxes_frame_left D hD] at h

/-- Express a tensor with bounded singleton ranks in uniform local dimensions,
preserving all cut errors. Zero padding is allowed. -/
theorem bounded_cutErrors (X : Arr F b) (h : ∀ i, (flat {i} X).rank ≤ n) :
    ∃ W : Arr F (fun _ : Fin d => n),
      sqF W = sqF X ∧ ∀ k S, cutError k W S = cutError k X S := by
  obtain ⟨a,D,Y,ha,hD,rfl⟩ := singleton_frame X h
  obtain ⟨E,hE⟩ := padding_frame (F := F) ha
  exact ⟨mapAxes E Y,(sqF_frame E hE Y).trans (sqF_frame D hD Y).symm,
    fun k S => (cutError_mapAxes_frame E hE Y k S).trans
      (cutError_mapAxes_frame D hD Y k S).symm⟩

/-- Section S2 in the projected coordinates of Section S3. Each local
dimension is exactly R and both error comparisons hold for every cut. -/
theorem testCondition.compress (hn : 1 ≤ n) (hC : testCondition n (testTheta n) C)
    (hstep : IntersectionBound X) (hε : 0 ≤ ε) (htest : ∀ j, cutError n X (C j) ≤ ε) :
    ∃ W : Arr F (fun _ : Fin d => testDimension n d),
      (∀ k S, cutError k W S ≤ cutError k X S) ∧
      ∀ k S, cutError k X S ≤ 2^(testLength n d + 1) * √(d : ℝ) * ε + cutError k W S := by
  obtain ⟨X₀,h₀,he,hm⟩ := hC.project hn hstep hε htest
  obtain ⟨W,_,hw⟩ := bounded_cutErrors X₀ h₀
  refine ⟨W,fun k S => (hw k S).trans_le (hm k S),?_⟩
  intro k S
  rw [hw k S,← sub_le_iff_le_add]
  exact ((le_abs_self _).trans (rankDistance_lipschitz k X X₀ {S})).trans he

end SimApprox
end
end

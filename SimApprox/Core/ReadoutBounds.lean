module

public import SimApprox.Core.LetterSites
public import SimApprox.Core.LetterBounds

/-! # The two-sided readout estimate

Each word pair contributes the squared norm of a matrix indexed by the
two exceptional blocks. Regrouping these entries by the cut is an exact
permutation, so no dimension factor is needed for the exceptional sites.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Finset

variable {K α : Type} [NormedField K] {d r : ℕ} {m : Fin d → ℕ}
    {P E S G₁ G₂ : Finset (Fin d)}

/-- Separating P and E again recovers exactly the squared norm of the
exceptional matrix, even when S splits both blocks. -/
theorem sum_coreCoord_sq (hS : S ⊆ P ∪ E) (hPE : Disjoint P E)
    (A : Matrix (Coord m E) (Coord m P) K) :
    (∑ x : Coord m S, ∑ y : Coord m ((P ∪ E) \ S),
      ‖A (coreCoord subset_union_right x y) (coreCoord subset_union_left x y)‖ ^ 2) =
      matrixSqF A := by
  let e := (splitUnion m (show Disjoint S ((P ∪ E) \ S) from disjoint_sdiff)).symm.trans
    ((coordCongr m ((union_sdiff_of_subset hS).trans (union_comm P E))).trans
      (splitUnion m hPE.symm))
  have h := e.sum_comp (fun p => ‖A p.1 p.2‖ ^ 2)
  simp only [Fintype.sum_prod_type] at h
  exact h

theorem sum_coreCoord_dot_le (hS : S ⊆ P ∪ E) (hPE : Disjoint P E)
    (C : Matrix (Coord m E) (Fin r) K) (L : Matrix (Coord m P) (Fin r) K)
    (M N : Matrix (Fin r) (Fin r) K) :
    (∑ x : Coord m S, ∑ y : Coord m ((P ∪ E) \ S),
      ‖dotProduct (C (coreCoord subset_union_right x y))
          (N.mulVec (L (coreCoord subset_union_left x y))) -
        dotProduct (C (coreCoord subset_union_right x y))
          (M.mulVec (L (coreCoord subset_union_left x y)))‖ ^ 2) ≤
      matrixSqF (M - N) * matrixSqF C * matrixSqF L := by
  calc
    _ = matrixSqF (C * (M - N) * L.transpose) := by
      rw [← sum_coreCoord_sq hS hPE]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      rw [norm_sub_rev, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply,
        Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
      rfl
    _ ≤ matrixSqF (C * (M - N)) * matrixSqF L.transpose := matrixSqF_mul_le _ _
    _ ≤ _ := by
      rw [matrixSqF_transpose, mul_comm (matrixSqF (M - N))]
      exact mul_le_mul_of_nonneg_right (matrixSqF_mul_le _ _) (matrixSqF_nonneg _)


/-- Error of the two approximate word families after the residual
contraction. Only the norms of the exceptional factors enter this bound. -/
def readoutError {W : Type} [Fintype W]
    (X₁ X₂ Y₁ Y₂ : W → Matrix (Fin r) (Fin r) K) (Z : Matrix (Fin r) (Fin r) K)
    (c l : ℝ) : ℝ :=
  ∑ w, ∑ t, matrixSqF (X₁ w * X₂ t * Z - Y₁ w * Y₂ t * Z) * c * l

theorem small_readoutError {W : Type} [Fintype W] {ρ c l : ℕ → ℝ}
    {X₁ X₂ Y₁ Y₂ : ℕ → W → Matrix (Fin r) (Fin r) K}
    {Z : ℕ → Matrix (Fin r) (Fin r) K} (hρ : IsScale ρ)
    (h₁ : ∀ w, ReadEstimate ρ (fun j => X₁ j w) (fun j => Y₁ j w))
    (h₂ : ∀ w, ReadEstimate ρ (fun j => X₂ j w) (fun j => Y₂ j w))
    (hZ : Moderate ρ (fun j => matrixSqF (Z j))) (hc : Moderate ρ c) (hl : Moderate ρ l) :
    Small ρ (fun j => readoutError (X₁ j) (X₂ j) (Y₁ j) (Y₂ j) (Z j) (c j) (l j)) := by
  unfold readoutError
  refine small_finite_sum hρ fun w => small_finite_sum hρ fun t => ?_
  have he := ((h₁ w).mul (h₂ t) hρ).mul (ReadEstimate.refl hρ hZ) hρ
  exact (he.error.mul_moderate hc hρ).mul_moderate hl hρ

private theorem matrixSqF_word_pairs {I J W : Type} [Fintype I] [Fintype J] [Fintype W]
    (M : Matrix (I × W) (J × W) K) :
    matrixSqF M = ∑ w, ∑ t, ∑ x, ∑ y, ‖M (x,w) (y,t)‖ ^ 2 := by
  simp only [matrixSqF,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_comm (f := fun t x => ∑ y, ‖M (x,w) (y,t)‖ ^ 2)]
  exact sum_congr rfl fun _ _ => sum_comm

section Core
variable [Fintype α]
    (hS : S ⊆ P ∪ E) (hPE : Disjoint P E)
    (h₁ : G₁ ⊆ (P ∪ E)ᶜ) (h₂ : G₂ ⊆ (P ∪ E)ᶜ) (hd : Disjoint G₁ G₂)
    (F : Matrix (Word α (r ^ 2)) (Coord m G₁) K)
    (G : Matrix (Word α (r ^ 2)) (Coord m G₂) K)
    (f : Coord m ((P ∪ E)ᶜ \ (G₁ ∪ G₂)) → K)
    (T : α → Matrix (Fin r) (Fin r) K) (hT : ∀ i j, Commute (T i) (T j))
    (C : Matrix (Coord m E) (Fin r) K) (L : Matrix (Coord m P) (Fin r) K)
    (B₁ : Coord m G₁ → Matrix (Fin r) (Fin r) K)
    (B₂ : Coord m G₂ → Matrix (Fin r) (Fin r) K)
    (B₀ : Coord m ((P ∪ E)ᶜ \ (G₁ ∪ G₂)) → Matrix (Fin r) (Fin r) K)
    (D₁ D₂ : Matrix (Fin r) (Fin r) K) (hD : D₂ ∈ Algebra.adjoin K (Set.range T))
    (hZ : contractMatrices f B₀ ∈ Algebra.adjoin K (Set.range T))
    {X : Arr K m}
    (hX : ∀ a, X a = dotProduct (C (split_equiv m E a).1)
      ((B₁ (split_equiv m G₁ a).1 * B₂ (split_equiv m G₂ a).1 *
        B₀ (split_equiv m ((P ∪ E)ᶜ \ (G₁ ∪ G₂)) a).1).mulVec (L (split_equiv m P a).1)))

include hS h₁ h₂ hd hPE hT hD hZ hX

/-- The full exceptional readout differs from the absorbed kernel by the
sum of the errors of the word pairs. -/
theorem coreMatrix_readout_error :
    matrixSqF (coreMatrix T (C * (D₁ * D₂ * contractMatrices f B₀)) L S -
      wordReadout hS h₁ h₂ hd F G f X) ≤
    readoutError (fun w => contractMatrices (F w) B₁) (fun w => contractMatrices (G w) B₂)
      (fun w => D₁ * wordEval T w) (fun w => D₂ * wordEval T w)
      (contractMatrices f B₀) (matrixSqF C) (matrixSqF L) := by
  rw [matrixSqF_word_pairs,readoutError]
  apply sum_le_sum
  intro w _
  apply sum_le_sum
  intro t _
  simp only [Matrix.sub_apply, coreMatrix_absorb T hT C L D₁ D₂ _ hD hZ,
    wordReadout_entry hS h₁ h₂ hd F G f C L B₁ B₂ B₀ hX]
  exact sum_coreCoord_dot_le hS hPE C L _ _


/-- The finite comparison before taking any limit. It is uniform in the
choice of the exceptional cut. -/
theorem coreMatrix_readout_approx {η : ℝ} (hη : Cutwise r X η) (hf : ∑ k, ‖f k‖ ^ 2 = 1) :
    ∃ M : Matrix (Coord m S × Word α (r ^ 2))
      (Coord m ((P ∪ E) \ S) × Word α (r ^ 2)) K, M.rank ≤ r ∧
      matrixSqF (coreMatrix T (C * (D₁ * D₂ * contractMatrices f B₀)) L S - M) ≤
        2 * (readoutError (fun w => contractMatrices (F w) B₁)
          (fun w => contractMatrices (G w) B₂) (fun w => D₁ * wordEval T w)
          (fun w => D₂ * wordEval T w) (contractMatrices f B₀) (matrixSqF C) (matrixSqF L) +
          η * (matrixSqF F * matrixSqF G)) := by
  obtain ⟨M,hM,he⟩ := core_readout_approx hS h₁ h₂ hd F G f T
    (C * (D₁ * D₂ * contractMatrices f B₀)) L hη hf
  refine ⟨M,hM,he.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) zero_le_two)⟩
  exact coreMatrix_readout_error hS hPE h₁ h₂ hd F G f T hT C L B₁ B₂ B₀ D₁ D₂ hD hZ hX

end Core


/-- Equation (11), with the entire family of rows bounded together. -/
def HasWordReadout {I : ℕ → Type} [∀ j, Fintype (I j)] [Fintype α]
    (ρ : ℕ → ℝ) (B : (j : ℕ) → I j → Matrix (Fin r) (Fin r) K)
    (D : ℕ → Matrix (Fin r) (Fin r) K) (T : ℕ → α → Matrix (Fin r) (Fin r) K) : Prop :=
  ∃ F : (j : ℕ) → Matrix (Word α (r^2)) (I j) K,
    Moderate ρ (fun j => matrixSqF (F j)) ∧ ∀ w,
      ReadEstimate ρ (fun j => contractMatrices (F j w) (B j))
        (fun j => D j * wordEval (T j) w)

/-- All rows in (11) from the one-letter estimates. -/
theorem hasWordReadout_of_letters {I : ℕ → Type} [∀ j, Fintype (I j)] [Fintype α]
    [∀ j, DecidableEq (I j)] {ρ C : ℕ → ℝ} {l : ℕ} (hρ : IsScale ρ)
    {B : (j : ℕ) → I j → Matrix (Fin r) (Fin r) K} {D : ℕ → Matrix (Fin r) (Fin r) K}
    {Y : ℕ → Fin (r^2) → Fin l → Matrix (Fin r) (Fin r) K}
    (h : ∀ j, ReadsGroups (B j) (D j) (Y j))
    (c : ℕ → Fin (r^2) → α → Fin l → K) (T : ℕ → α → Matrix (Fin r) (Fin r) K)
    (hC : Moderate ρ C) (hc : ∀ j b a i, ‖c j b a i‖ ≤ C j)
    (hD : Moderate ρ (fun j => matrixSqF (D j)))
    (he : ∀ b a, ReadEstimate ρ (fun j => readLetter (Y j) (c j) b a) (fun j => T j a)) :
    HasWordReadout ρ B D T := by
  refine ⟨fun j => letterRows (h j) (c j), ?_,contract_letterRows_estimate hρ h c T hD he⟩
  have hAbs : Moderate ρ (fun j => |C j|) := by
    exact hC.mono hρ (Filter.Eventually.of_forall fun _ => by rw [abs_abs])
  exact moderate_letterRows hρ ((moderate_const hρ 1).add hAbs hρ)
    (fun j => le_add_of_nonneg_right (abs_nonneg (C j))) h c
    (fun j b a i => (hc j b a i).trans ((le_abs_self _).trans
      (le_add_of_nonneg_left zero_le_one)))


theorem entry_le_sqrt_error {I J : Type} [Fintype I] [Fintype J]
    {A B : Matrix I J K} {δ : ℝ} (h : matrixSqF (A - B) ≤ δ) (u : I) (v : J) :
    ‖A u v - B u v‖ ≤ √δ := by
  apply Real.le_sqrt_of_sq_le
  change ‖(A - B) u v‖ ^ 2 ≤ δ
  have hu : (∑ y, ‖(A - B) u y‖ ^ 2) ≤ matrixSqF (A - B) :=
    single_le_sum (f := fun x => ∑ y, ‖(A - B) x y‖ ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ u)
  exact (single_le_sum (f := fun y => ‖(A - B) u y‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ v)).trans (hu.trans h)

section Sequence
variable [Fintype α] {ρ η : ℕ → ℝ} {d : ℕ → ℕ} {m : (j : ℕ) → Fin (d j) → ℕ}
    {P E G₁ G₂ : (j : ℕ) → Finset (Fin (d j))}
    (hρ : IsScale ρ) (hPE : ∀ j, Disjoint (P j) (E j))
    (h₁ : ∀ j, G₁ j ⊆ (P j ∪ E j)ᶜ) (h₂ : ∀ j, G₂ j ⊆ (P j ∪ E j)ᶜ)
    (hd : ∀ j, Disjoint (G₁ j) (G₂ j))
    {f : (j : ℕ) → Coord (m j) ((P j ∪ E j)ᶜ \ (G₁ j ∪ G₂ j)) → K}
    {T : ℕ → α → Matrix (Fin r) (Fin r) K} (hT : ∀ j a b, Commute (T j a) (T j b))
    {C : (j : ℕ) → Matrix (Coord (m j) (E j)) (Fin r) K}
    {L : (j : ℕ) → Matrix (Coord (m j) (P j)) (Fin r) K}
    {B₁ : (j : ℕ) → Coord (m j) (G₁ j) → Matrix (Fin r) (Fin r) K}
    {B₂ : (j : ℕ) → Coord (m j) (G₂ j) → Matrix (Fin r) (Fin r) K}
    {B₀ : (j : ℕ) → Coord (m j) ((P j ∪ E j)ᶜ \ (G₁ j ∪ G₂ j)) →
      Matrix (Fin r) (Fin r) K}
    {D₁ D₂ : ℕ → Matrix (Fin r) (Fin r) K}
    (hD : ∀ j, D₂ j ∈ Algebra.adjoin K (Set.range (T j)))
    (hZ : ∀ j, contractMatrices (f j) (B₀ j) ∈ Algebra.adjoin K (Set.range (T j)))
    {X : (j : ℕ) → Arr K (m j)}
    (hX : ∀ j a, X j a = dotProduct (C j (split_equiv (m j) (E j) a).1)
      ((B₁ j (split_equiv (m j) (G₁ j) a).1 * B₂ j (split_equiv (m j) (G₂ j) a).1 *
        B₀ j (split_equiv (m j) ((P j ∪ E j)ᶜ \ (G₁ j ∪ G₂ j)) a).1).mulVec
          (L j (split_equiv (m j) (P j) a).1)))
    (hcut : ∀ j, Cutwise r (X j) (η j)) (hη : Small ρ η)
    (hf : ∀ j, ∑ k, ‖f j k‖ ^ 2 = 1)
    (hC : Moderate ρ (fun j => matrixSqF (C j))) (hL : Moderate ρ (fun j => matrixSqF (L j)))
    (hZm : Moderate ρ (fun j => matrixSqF (contractMatrices (f j) (B₀ j))))
    (hr₁ : HasWordReadout ρ B₁ D₁ T) (hr₂ : HasWordReadout ρ B₂ D₂ T)

include hρ hPE h₁ h₂ hd hT hD hZ hX hcut hη hf hC hL hZm hr₁ hr₂

/-- Lemma 7.2 in squared Frobenius norm, with a single negligible bound
that works for all exceptional cuts of all the models in the sequence. -/
theorem two_sided_readout_sq :
    ∃ δ, Small ρ δ ∧ ∀ j S, S ⊆ P j ∪ E j →
      ∃ B : Matrix (Coord (m j) S × Word α (r^2))
        (Coord (m j) ((P j ∪ E j) \ S) × Word α (r^2)) K, B.rank ≤ r ∧
        matrixSqF (coreMatrix (T j) (C j * (D₁ j * D₂ j * contractMatrices (f j) (B₀ j)))
          (L j) S - B) ≤ δ j := by
  obtain ⟨F,hF,heF⟩ := hr₁
  obtain ⟨G,hG,heG⟩ := hr₂
  have he := small_readoutError hρ heF heG hZm hC hL
  have hδ := (he.add (hη.mul_moderate (hF.mul hG hρ) hρ) hρ).mul_moderate (moderate_const hρ 2) hρ
  simp only [mul_comm _ (2:ℝ)] at hδ
  refine ⟨_, hδ, ?_⟩
  intro j S hS
  exact coreMatrix_readout_approx hS (hPE j) (h₁ j) (h₂ j) (hd j) (F j) (G j) (f j)
    (T j) (hT j) (C j) (L j) (B₁ j) (B₂ j) (B₀ j) (D₁ j) (D₂ j) (hD j) (hZ j) (hX j)
    (hcut j) (hf j)

/-- Lemma 7.2 in the entrywise form used for simultaneous repair of the
bounded word kernels. No dependence on the exceptional cut enters δ. -/
theorem two_sided_readout :
    ∃ δ, Small ρ δ ∧ ∀ j S, S ⊆ P j ∪ E j →
      ∃ B : Matrix (Coord (m j) S × Word α (r^2))
        (Coord (m j) ((P j ∪ E j) \ S) × Word α (r^2)) K, B.rank ≤ r ∧
        ∀ u v, ‖coreMatrix (T j) (C j * (D₁ j * D₂ j * contractMatrices (f j) (B₀ j)))
          (L j) S u v - B u v‖ ≤ δ j := by
  obtain ⟨δ,hδ,h⟩ := two_sided_readout_sq hρ hPE h₁ h₂ hd hT hD hZ hX hcut hη hf hC hL hZm hr₁ hr₂
  refine ⟨_,hδ.sqrt hρ,fun j S hS => ?_⟩
  obtain ⟨B,hr,he⟩ := h j S hS
  exact ⟨B,hr,entry_le_sqrt_error he⟩

end Sequence
end SimApprox
end
end

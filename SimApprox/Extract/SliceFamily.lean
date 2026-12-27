module

public import SimApprox.Extract.SliceInput

/-! # Fitting all good singleton slices of a reference cut

The same change of product basis works for every approximate
concatenation. The resulting estimates use squared norms and are
uniform in the number of sites. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {d q n r : ℕ} {F J : Type} [RCLike F] {δ γ c η : ℝ}

theorem siteSlice_sqF_le {b : Fin q → ℕ} [Fintype J]
    (U : Matrix (FullIdx b) J F) (i : Fin q) (a : Fin (b i)) :
    matrixSqF (siteSlice U i a) ≤ matrixSqF U := by
  rw [← matrixSqF_moveBlock {i} U]
  simp only [siteSlice, matrixSqF, Matrix.submatrix_apply, id_eq, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => ?_
  apply Finset.single_le_sum (f := fun y => ‖moveBlock {i} U x (j, y)‖ ^ 2) _
    (Finset.mem_univ ((singletonCoord b i).symm a))
  exact fun _ _ => sq_nonneg _

/-- The local fit can be applied directly to the transposed cut,
after moving one coordinate and permuting its columns. -/
theorem MoveBudget.fit_site {b : Fin q → ℕ} [Fintype J]
    (U : Matrix (FullIdx b) (Fin r) F) (L : Matrix J (Fin r) F)
    (h : MoveBudget (U * Lᵀ) r η) (hl : Lᴴ * L = 1) (i : Fin q)
    (a₀ : Fin (b i)) (hδ : 0 < δ) (hsmall : 4 * η ≤ δ)
    (hmin : SliceLower (siteSlice U i a₀) δ) :
    ∃ M : Fin (b i) → Matrix (Fin r) (Fin r) F, M a₀ = 1 ∧
      ∀ a, δ * matrixSqF (M a) ≤ 8 * (matrixSqF (siteSlice U i a) + η) ∧
        matrixSqF (siteSlice U i a - siteSlice U i a₀ * M a) ≤
          2 * (η + η * matrixSqF (M a)) := by
  obtain ⟨Z, hz, he⟩ := h i
  let e : (Fin (b i) × J) ≃ J × Coord b {i} :=
    (Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) (singletonCoord b i).symm)
  let R := fun M : Matrix (FullIdx b) J F =>
    (moveBlock {i} M).submatrix (Equiv.refl _) e
  have hR : matrixSqF (R (U * Lᵀ) - R Z) ≤ η :=
    (matrixSqF_reindex (Equiv.refl _) e (moveBlock {i} (U * Lᵀ - Z))).trans_le
      ((matrixSqF_moveBlock _ _).trans_le he)
  exact exists_slice_family_fit L (siteSlice U i) (R (U * Lᵀ)) (R Z) hl
    (fun _ _ _ => rfl) ((Matrix.rank_submatrix _ _ _).trans_le hz) hR a₀ hδ hsmall hmin

/-- Uniform squared bound on each right multiplier on a good site. -/
def sliceMatrixBound (δ η : ℝ) : ℝ := 8 * (4 + η) / δ

/-- Corresponding uniform squared bound on each fitted slice error. -/
def sliceErrorBound (δ η : ℝ) : ℝ := 2 * (η + η * sliceMatrixBound δ η)

/-- Simultaneous estimates on all sites outside E. The first coordinate
can be any prescribed index in the new basis. -/
structure SliceRelations (U : Matrix (FullIdx (fun _ : Fin q => n)) (Fin r) F)
    (a₀ : Fin n) (E : Finset (Fin q)) (M : Fin q → Fin n → Matrix (Fin r) (Fin r) F)
    (δ R ε : ℝ) : Prop where
  one : ∀ i, M i a₀ = 1
  leading : ∀ i ∉ E, SliceLower (siteSlice U i a₀) δ
  bound : ∀ i ∉ E, ∀ a, matrixSqF (M i a) ≤ R
  error : ∀ i ∉ E, ∀ a, matrixSqF (siteSlice U i a - siteSlice U i a₀ * M i a) ≤ ε
  pair : ∀ S : Finset (Fin q), Disjoint S E → S.card = 2 → HasSliceContraction U S δ

theorem exists_slice_relations [Fintype J]
    (U : Matrix (FullIdx (fun _ : Fin q => n)) (Fin r) F)
    (L : Matrix J (Fin r) F) (a₀ : Fin n) (hL : Lᴴ * L = 1)
    (hU : matrixSqF U ≤ 4) (hu : SliceLower U γ) (h : MoveBudget (U * Lᵀ) r η)
    (hγ : 0 < γ) (hc : 0 < c) (hblock : BlockLowerBound F r 2 n c)
    (hη : 0 ≤ η) (hsmall : 4 * η ≤ c * γ) :
    ∃ (E : Finset (Fin q)) (D : Fin q → Matrix (Fin n) (Fin n) F)
      (M : Fin q → Fin n → Matrix (Fin r) (Fin r) F),
      E.card ≤ 2 * (r - 1) ∧ (∀ i, (D i)ᴴ * D i = 1) ∧
      SliceRelations (rowMap D * U) a₀ E M (c * γ)
        (sliceMatrixBound (c * γ) η) (sliceErrorBound (c * γ) η) := by
  obtain ⟨E,D,he,hd,hfirst,hpair⟩ :=
    exists_good_slice_axes U (fun _ => a₀) hγ hu hc hblock (fun _ => le_rfl)
  let V := rowMap D * U
  have hv : MoveBudget (V * Lᵀ) r η := by
    unfold V
    rw [Matrix.mul_assoc]
    exact h.change D hd
  have hnorm : matrixSqF V ≤ 4 := (matrixSqF_frame _ (rowMap_frame D hd) U).trans_le hU
  have hsite (i : Fin q) : ∃ M : Fin n → Matrix (Fin r) (Fin r) F, M a₀ = 1 ∧
      (i ∉ E → ∀ a, matrixSqF (M a) ≤ sliceMatrixBound (c * γ) η ∧
        matrixSqF (siteSlice V i a - siteSlice V i a₀ * M a) ≤ sliceErrorBound (c * γ) η) := by
    by_cases hi : i ∈ E
    · exact ⟨fun _ => 1, rfl, fun h => (h hi).elim⟩
    obtain ⟨M, hm, hfit⟩ := MoveBudget.fit_site V L hv hL i a₀ (mul_pos hc hγ)
      hsmall (hfirst i hi)
    refine ⟨M, hm, fun _ a => ?_⟩
    have hb : matrixSqF (M a) ≤ sliceMatrixBound (c * γ) η := by
      apply (le_div_iff₀' (mul_pos hc hγ)).mpr
      exact (hfit a).1.trans (mul_le_mul_of_nonneg_left
        (add_le_add ((siteSlice_sqF_le _ _ _).trans hnorm) le_rfl) (by positivity))
    exact ⟨hb, (hfit a).2.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hη)) (by positivity))⟩
  choose M hm hfit using hsite
  exact ⟨E,D,M,he,hd,hm,hfirst,fun i hi a => (hfit i hi a).1,
    fun i hi a => (hfit i hi a).2,hpair⟩

/-- Obtain a common family of right multipliers from the reference cut
and the cutwise budget of the original tensor. -/
theorem ReferenceCut.sliceFamily {X : Arr F (fun _ : Fin d => n)}
    (h : ReferenceCut r X γ) (hX : Cutwise r X η) (a₀ : Fin n)
    (hγ : 0 < γ) (hc : 0 < c) (hblock : BlockLowerBound F r 2 n c)
    (hη : 0 ≤ η) (hsmall : 4 * η ≤ c * γ) :
    ∃ (P : Finset (Fin d)) (e : Fin Pᶜ.card ≃ ↥Pᶜ)
      (L : Matrix (Coord (fun _ => n) P) (Fin r) F)
      (U : Matrix (FullIdx (fun _ : Fin Pᶜ.card => n)) (Fin r) F)
      (E : Finset (Fin Pᶜ.card)) (D : Fin Pᶜ.card → Matrix (Fin n) (Fin n) F)
      (M : Fin Pᶜ.card → Fin n → Matrix (Fin r) (Fin r) F),
      P.card ≤ r - 1 ∧ referenceRows e X = U * Lᵀ ∧ Lᴴ * L = 1 ∧ matrixSqF U ≤ 4 ∧
      SliceLower U γ ∧ E.card ≤ 2 * (r - 1) ∧ (∀ i, (D i)ᴴ * D i = 1) ∧
      SliceRelations (rowMap D * U) a₀ E M (c * γ)
        (sliceMatrixBound (c * γ) η) (sliceErrorBound (c * γ) η) := by
  obtain ⟨P,e,L,U,hp,hZ,hL,hU,hu,hb⟩ := h.rows hX a₀
  obtain ⟨E,D,M,he,hd,hfit⟩ :=
    exists_slice_relations U L a₀ hL hU hu hb hγ hc hblock hη hsmall
  exact ⟨P,e,L,U,E,D,M,hp,hZ,hL,hU,hu,he,hd,hfit⟩

end SimApprox
end
end

module

public import SimApprox.Extract.SliceFamily

/-! # Two orders of restricting a pair of sites

A further slice restricts rows of the first one by an injective map,
so it preserves the same squared error budget. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {q n r : ℕ} {m : Fin q → ℕ} {F I J K : Type} [RCLike F]

private theorem restrict_matrix_sqF [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I K F) (f : J → I) (hf : Function.Injective f) :
    matrixSqF (A.submatrix f id) ≤ matrixSqF A := by
  classical
  simp only [matrixSqF, Matrix.submatrix_apply, id_eq]
  rw [← Finset.sum_image (f := fun i => ∑ k, ‖A i k‖ ^ 2) hf.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Fix all coordinates of the row block S at once. -/
def blockSlice (U : Matrix (FullIdx m) J F) (S : Finset (Fin q)) (a : Coord m S) :
    Matrix (Coord m Sᶜ) J F :=
  (moveBlock S U).submatrix id (fun j => (j, a))

private def remainingRows (S : Finset (Fin q)) (i : Fin q) (a : Coord m S)
    (w : Coord m Sᶜ) : Coord m {i}ᶜ :=
  fun t => (split_equiv m S).symm (a, w) t.val

private theorem remainingRows_injective (S : Finset (Fin q)) {i : Fin q}
    (hi : i ∈ S) (a : Coord m S) : Function.Injective (remainingRows S i a) := by
  intro w v h
  funext t
  have ht := Finset.mem_compl.mp t.property
  have hti : t.val ≠ i := fun e => ht (e.symm ▸ hi)
  have he := congrFun h ⟨t.val, Finset.mem_compl.mpr (mt Finset.mem_singleton.mp hti)⟩
  simpa only [remainingRows, split_equiv, Equiv.coe_fn_symm_mk, dite_eq_right ht] using he

private theorem remainingRows_eq (S : Finset (Fin q)) (i : Fin q)
    (a b : Coord m S) (hab : ∀ t : S, t.val ≠ i → a t = b t) :
    remainingRows S i a = remainingRows S i b := by
  funext w t
  have hti := mt Finset.mem_singleton.mpr (Finset.mem_compl.mp t.property)
  dsimp only [remainingRows, split_equiv, Equiv.coe_fn_symm_mk]
  split
  · exact hab _ hti
  rfl

omit [RCLike F] in
private theorem blockSlice_site (U : Matrix (FullIdx m) J F) (S : Finset (Fin q))
    {i : Fin q} (hi : i ∈ S) (a : Coord m S) :
    blockSlice U S a =
      (siteSlice U i (a ⟨i, hi⟩)).submatrix (remainingRows S i a) id := by
  ext w j
  change U ((split_equiv m S).symm (a, w)) j =
    U ((split_equiv m {i}).symm ((singletonCoord m i).symm (a ⟨i, hi⟩),
      remainingRows S i a w)) j
  apply congrArg (fun z => U z j)
  funext k
  by_cases hk : k = i
  · subst k
    dsimp only [split_equiv, Equiv.coe_fn_symm_mk]
    rw [dite_eq_left hi, dite_eq_left (Finset.mem_singleton_self i)]
    rfl
  dsimp only [split_equiv, Equiv.coe_fn_symm_mk]
  rw [dite_eq_right (mt Finset.mem_singleton.mp hk)]
  rfl

variable {U : Matrix (FullIdx (fun _ : Fin q => n)) (Fin r) F} {a₀ : Fin n}
    {E : Finset (Fin q)} {M : Fin q → Fin n → Matrix (Fin r) (Fin r) F}
    {δ R ε : ℝ}

/-- Apply a singleton relation after fixing arbitrary other sites. -/
theorem SliceRelations.block_error (h : SliceRelations U a₀ E M δ R ε)
    (S : Finset (Fin q)) {i : Fin q} (hi : i ∈ S) (hgood : i ∉ E)
    (a b : Coord (fun _ => n) S) (hb : b ⟨i, hi⟩ = a₀)
    (hab : ∀ t : S, t.val ≠ i → a t = b t) :
    matrixSqF (blockSlice U S a - blockSlice U S b * M i (a ⟨i, hi⟩)) ≤ ε := by
  rw [blockSlice_site U S hi a, blockSlice_site U S hi b, hb, remainingRows_eq S i a b hab]
  let A := siteSlice U i (a ⟨i,hi⟩) - siteSlice U i a₀ * M i (a ⟨i,hi⟩)
  exact (restrict_matrix_sqF A _ (remainingRows_injective S hi b)).trans
    (h.error i hgood (a ⟨i,hi⟩))

/-- Coordinates in a block of two distinct sites. -/
def pairCoord (i j : Fin q) (a b : Fin n) : Coord (fun _ => n) {i,j} :=
  fun t => if t.val = i then a else b

/-- The rectangular slice with i fixed at a and j at b. -/
def pairSlice (U : Matrix (FullIdx (fun _ : Fin q => n)) (Fin r) F)
    (i j : Fin q) (a b : Fin n) := blockSlice U {i,j} (pairCoord i j a b)

theorem SliceRelations.pair_left (h : SliceRelations U a₀ E M δ R ε)
    {i : Fin q} (hi : i ∉ E) (j : Fin q) (a b : Fin n) :
    matrixSqF (pairSlice U i j a b - pairSlice U i j a₀ b * M i a) ≤ ε := by
  have he := h.block_error {i,j} (Finset.mem_insert_self _ _) hi
    (pairCoord i j a b) (pairCoord i j a₀ b) (by simp [pairCoord])
    (fun t ht => by simp [pairCoord, ht])
  simpa only [pairSlice, pairCoord, ite_true] using he

theorem SliceRelations.pair_right (h : SliceRelations U a₀ E M δ R ε)
    {i j : Fin q} (hij : i ≠ j) (hj : j ∉ E) (a b : Fin n) :
    matrixSqF (pairSlice U i j a b - pairSlice U i j a a₀ * M j b) ≤ ε := by
  have he := h.block_error {i,j} (by simp : j ∈ ({i,j} : Finset (Fin q))) hj
    (pairCoord i j a b) (pairCoord i j a a₀) (by simp [pairCoord, Ne.symm hij]) (by
      intro t ht
      have he : t.val = i := (Finset.mem_insert.mp t.property).resolve_right
        (mt Finset.mem_singleton.mp ht)
      simp [pairCoord, he])
  simpa only [pairSlice, pairCoord, ite_eq_right (Ne.symm hij)] using he

/-- Consecutive applications of the two singleton relations approximate
the double slice through the double reference coordinate. -/
theorem SliceRelations.pair_product (h : SliceRelations U a₀ E M δ R ε)
    (hε : 0 ≤ ε) {i j : Fin q} (hij : i ≠ j) (hi : i ∉ E) (hj : j ∉ E) (a b : Fin n) :
    matrixSqF (pairSlice U i j a b - pairSlice U i j a₀ a₀ * (M i a * M j b)) ≤
      2 * (ε + ε * R) := by
  apply (matrixSqF_sub_le _ (pairSlice U i j a a₀ * M j b) _).trans
  refine mul_le_mul_of_nonneg_left (add_le_add (h.pair_right hij hj a b) ?_) (by positivity)
  rw [← Matrix.mul_assoc, ← Matrix.sub_mul]
  exact (matrixSqF_mul_le _ _).trans
    (mul_le_mul (h.pair_left hi j a a₀) (h.bound j hj b) (matrixSqF_nonneg _) hε)

end SimApprox
end
end

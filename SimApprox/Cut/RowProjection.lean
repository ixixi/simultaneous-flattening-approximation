module

public import SimApprox.Cut.RowMap
public import SimApprox.Cut.Isometry
public import SimApprox.Cut.Regroup

/-! # Isometric compression of the row blocks of a flattening

For each block, take a frame spanning the columns of its cut witness.
Apply the associated projections one at a time. The orthogonality estimate
compares each step with its original witness, so the squared costs add.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {q k : ℕ} {b c : Fin q → ℕ} {J K : Type} [RCLike K]

theorem row_frame_of_witness [Fintype J] (i : Fin q) (Z : Matrix (FullIdx b) J K) :
    ∃ (r : ℕ) (D : Matrix (Fin (b i)) (Fin r) K),
      r ≤ (rowCut {i} Z).rank ∧ Dᴴ * D = 1 ∧
      rowMap (onlyAxis b i (D * Dᴴ)) * Z = Z := by
  let e := singletonCoord b i
  let M := rowCut {i} Z
  let W := M.submatrix e.symm (Equiv.refl _)
  obtain ⟨r,D,hr,hD,hW⟩ := exists_column_frame W
  refine ⟨r,D,hr.trans_eq (M.rank_submatrix e.symm (Equiv.refl _)),hD,?_⟩
  have hp : (D * Dᴴ).submatrix e e * M = M := by
    have h := congrArg (fun L : Matrix (Fin (b i)) (J × Coord b {i}ᶜ) K =>
      L.submatrix e (Equiv.refl _)) hW
    change (D * Dᴴ * W).submatrix e (Equiv.refl _) = W.submatrix e (Equiv.refl _) at h
    rw [← Matrix.submatrix_mul_equiv _ _ _ e] at h
    have hc : W.submatrix e (Equiv.refl _) = M := by
      ext x y
      simp only [W, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.refl_apply]
    rwa [hc] at h
  ext a j
  suffices (rowMap (onlyAxis b i (D * Dᴴ)) * Z).col j = Z.col j from congrFun this a
  apply (flatEquiv K b {i}).injective
  simp only [flatEquiv, Equiv.coe_fn_mk]
  rw [rowMap_onlyAxis_col]
  ext u v
  exact congrArg (fun L => L u (j,v)) hp

private theorem lift_projection (i : Fin q) (D : Matrix (Fin (b i)) (Fin k) K)
    (hD : Dᴴ * D = 1) :
    let P := rowMap (onlyAxis b i (D * Dᴴ))
    Pᴴ = P ∧ P * P = P := by
  let A := onlyAxis b i (D * Dᴴ)
  have hA (j : Fin q) : (A j)ᴴ = A j ∧ A j * A j = A j := by
    by_cases h : j = i
    · subst j
      rw [show A i = D * Dᴴ from Function.update_self ..]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, true_and]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ, hD, Matrix.one_mul]
    rw [show A j = 1 from Function.update_of_ne h _ _]
    simp
  change (rowMap A)ᴴ = rowMap A ∧ rowMap A * rowMap A = rowMap A
  rw [rowMap_adjoint, ← rowMap_mul]
  exact ⟨congrArg rowMap (funext fun j => (hA j).1),
    congrArg rowMap (funext fun j => (hA j).2)⟩

variable [Fintype J]

private theorem row_projection_sum (M : Matrix (FullIdx b) J K)
    (D : ∀ i, Matrix (Fin (b i)) (Fin (c i)) K)
    (hd : ∀ i, (D i)ᴴ * D i = 1) (Z : Fin q → Matrix (FullIdx b) J K)
    (hz : ∀ i, rowMap (onlyAxis b i (D i * (D i)ᴴ)) * Z i = Z i)
    (T : Finset (Fin q)) :
    matrixSqF (M - rowMap (b := b) (c := b)
      (fun i => if i ∈ T then D i * (D i)ᴴ else 1) * M) ≤
        ∑ i ∈ T, matrixSqF (M - Z i) := by
  induction T using Finset.induction_on with
  | empty =>
    simp [rowMap_one, matrixSqF]
  | @insert i T hi ih =>
    let P := onlyAxis b i (D i * (D i)ᴴ)
    let A := fun j => if j ∈ T then D j * (D j)ᴴ else 1
    have he : (fun j => if j ∈ insert i T then D j * (D j)ᴴ else 1) =
        fun j => P j * A j := by
      funext j
      by_cases h : j = i
      · subst j
        rw [show P i = D i * (D i)ᴴ from Function.update_self ..]
        simp [A,hi]
      rw [show P j = 1 from Function.update_of_ne h _ _]
      simp [A,h]
    rw [he,rowMap_mul,Matrix.mul_assoc,Finset.sum_insert hi]
    obtain ⟨hs,hp⟩ := lift_projection (b := b) i (D i) (hd i)
    exact (matrixSqF_projection_step (rowMap P) hs hp M (rowMap A * M) (Z i) (hz i)).trans
      (add_le_add le_rfl ih)

/-- Compress all row factors simultaneously, without restricting the column format. -/
theorem compress_rows (M : Matrix (FullIdx b) J K) {η : ℝ}
    (h : ∀ i : Fin q, ∃ Z : Matrix (FullIdx b) J K,
      (rowCut {i} Z).rank ≤ k ∧ matrixSqF (M-Z) ≤ η) :
    ∃ (c : Fin q → ℕ) (D : ∀ i, Matrix (Fin (b i)) (Fin (c i)) K),
      (∀ i, c i ≤ k) ∧ (rowMap D)ᴴ * rowMap D = 1 ∧
      matrixSqF (M - rowMap D * ((rowMap D)ᴴ * M)) ≤ (q : ℝ) * η := by
  choose Z hr he using h
  choose c D hc hd hz using fun i => row_frame_of_witness i (Z i)
  refine ⟨c,D,fun i => (hc i).trans (hr i),rowMap_frame D hd,?_⟩
  have hp := row_projection_sum M D hd Z hz Finset.univ
  simp only [Finset.mem_univ, ite_true] at hp
  rw [← Matrix.mul_assoc,rowMap_adjoint,← rowMap_mul]
  exact hp.trans ((Finset.sum_le_sum (fun i _ => he i)).trans_eq (by simp))

end SimApprox
end
end

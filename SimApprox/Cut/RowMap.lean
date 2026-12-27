module

public import SimApprox.Cut.MoveBlock
public import SimApprox.Cut.Local

/-! # Product maps on grouped row axes

The column index is arbitrary. Moving a block of row coordinates into
the column index puts its matrix on the right, tensored with the identity
on the original columns. This also works for rectangular compression maps.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {q : ℕ} {b c e : Fin q → ℕ} {K J : Type} [RCLike K]

/-- Matrix acting on all row factors. -/
def rowMap (A : (i : Fin q) → Matrix (Fin (c i)) (Fin (b i)) K) :
    Matrix (FullIdx c) (FullIdx b) K :=
  Matrix.of fun u v => ∏ i, A i (u i) (v i)

theorem rowMap_one (b : Fin q → ℕ) (K : Type) [RCLike K] :
    rowMap (b := b) (c := b) (K := K) (fun _ => 1) = 1 := by
  ext u v
  simp only [rowMap, Matrix.of_apply, Matrix.one_apply, Fintype.prod_ite_zero,
    Finset.prod_const_one, ← funext_iff]

theorem rowMap_mul (A : (i : Fin q) → Matrix (Fin (e i)) (Fin (c i)) K)
    (B : (i : Fin q) → Matrix (Fin (c i)) (Fin (b i)) K) :
    rowMap (fun i => A i * B i) = rowMap A * rowMap B := by
  ext u v
  simp only [rowMap, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem rowMap_adjoint (A : (i : Fin q) → Matrix (Fin (c i)) (Fin (b i)) K) :
    (rowMap A)ᴴ = rowMap (fun i => (A i)ᴴ) := by
  ext u v
  simp only [rowMap, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod]

theorem rowMap_frame (A : (i : Fin q) → Matrix (Fin (b i)) (Fin (c i)) K)
    (h : ∀ i, (A i)ᴴ * A i = 1) : (rowMap A)ᴴ * rowMap A = 1 := by
  rw [rowMap_adjoint, ← rowMap_mul]
  simp only [h, rowMap_one]

theorem rowMap_col (A : (i : Fin q) → Matrix (Fin (c i)) (Fin (b i)) K)
    (M : Matrix (FullIdx b) J K) (j : J) :
    (rowMap A * M).col j = mapAxes A (M.col j) := rfl

/-- Arbitrary product maps cannot increase a rank with some of the row
axes moved to the column side. The right action uses ordinary transpose. -/
theorem rank_moveBlock_rowMap [Fintype J]
    (A : (i : Fin q) → Matrix (Fin (c i)) (Fin (b i)) K)
    (B : Finset (Fin q)) (M : Matrix (FullIdx b) J K) :
    (moveBlock B (rowMap A * M)).rank ≤ (moveBlock B M).rank := by
  classical
  let R : Matrix (J × Coord b B) (J × Coord c B) K :=
    Matrix.of fun u v => if u.1 = v.1 then blockMap A B v.2 u.2 else 0
  have he : moveBlock B (rowMap A * M) = blockMap A Bᶜ * moveBlock B M * R := by
    ext v p
    change (flat B ((rowMap A * M).col p.1))ᵀ v p.2 = _
    rw [rowMap_col, flat_mapAxes, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, ← Matrix.mul_assoc]
    simp only [R, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
      mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rfl
  rw [he]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- Read the coordinate at the only axis in a singleton cut. -/
def singletonCoord (b : Fin q → ℕ) (i : Fin q) : Coord b {i} ≃ Fin (b i) where
  toFun x := x ⟨i,Finset.mem_singleton_self i⟩
  invFun y j := Fin.cast (congrArg b (Finset.mem_singleton.mp j.property).symm) y
  left_inv x := by
    funext j
    obtain ⟨j,h⟩ := j
    obtain rfl := Finset.mem_singleton.mp h
    rfl
  right_inv _ := rfl

/-- Apply P on one row factor and leave every other factor fixed. -/
def onlyAxis (b : Fin q → ℕ) (i : Fin q) (P : Matrix (Fin (b i)) (Fin (b i)) K) :
    (j : Fin q) → Matrix (Fin (b j)) (Fin (b j)) K :=
  Function.update (fun _ => 1) i P

theorem rowMap_onlyAxis_col (i : Fin q) (P : Matrix (Fin (b i)) (Fin (b i)) K)
    (M : Matrix (FullIdx b) J K) (j : J) :
    flat {i} ((rowMap (onlyAxis b i P) * M).col j) =
      P.submatrix (singletonCoord b i) (singletonCoord b i) * flat {i} (M.col j) := by
  have hone : blockMap (onlyAxis b i P) {i}ᶜ = 1 :=
    blockMap_identity _ _ fun k hk =>
      Function.update_of_ne (fun h => Finset.mem_compl.mp hk (Finset.mem_singleton.mpr h)) _ _
  have hP : blockMap (onlyAxis b i P) {i} =
      P.submatrix (singletonCoord b i) (singletonCoord b i) := by
    ext u v
    simp only [blockMap, Matrix.of_apply]
    rw [Finset.prod_eq_single_of_mem (⟨i,Finset.mem_singleton_self i⟩ :
      ({i} : Finset (Fin q))) (Finset.mem_univ _) (by
        intro x _ hx
        exact (hx (Subtype.ext (Finset.mem_singleton.mp x.property))).elim)]
    rw [show onlyAxis b i P i = P from Function.update_self ..]
    rfl
  rw [rowMap_col, flat_mapAxes, hone, hP, Matrix.transpose_one, Matrix.mul_one]

end SimApprox
end
end

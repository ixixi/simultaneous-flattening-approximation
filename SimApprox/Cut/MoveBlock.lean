module

public import SimApprox.Cut.Compressed

/-! # The smaller cuts of a matrix with a factored row index

Move a block of row indices to the column side. A functional on that
block then acts purely on the right. Its Frobenius error cost is one,
independently of the size of the untouched column index. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {I J A K : Type} [Fintype I] [Fintype J] [Fintype A] [RCLike K]

/-- Contract A in the column index while preserving J. -/
def contractColumn (f : A → K) (M : Matrix I (J × A) K) : Matrix I J K :=
  Matrix.of fun i j => ∑ a, f a * M i (j,a)

omit [Fintype I] in
theorem rank_contractColumn (f : A → K) (M : Matrix I (J × A) K) :
    (contractColumn f M).rank ≤ M.rank := by
  classical
  let P : Matrix (J × A) J K := Matrix.of fun p j => if p.1 = j then f p.2 else 0
  have he : contractColumn f M = M * P := by
    ext i j
    simp [contractColumn, P, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_ite_irrel,
      mul_comm]
  rw [he]
  exact Matrix.rank_mul_le_left _ _

theorem matrixSqF_contractColumn (f : A → K) (hf : ∑ a, ‖f a‖ ^ 2 = 1)
    (M : Matrix I (J × A) K) : matrixSqF (contractColumn f M) ≤ matrixSqF M := by
  simp only [matrixSqF, Fintype.sum_prod_type, contractColumn, Matrix.of_apply]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq (by rw [hf, one_mul])

variable {d k : ℕ} {m : Fin d → ℕ}

def moveBlock (B : Finset (Fin d)) (M : Matrix (FullIdx m) J K) :
    Matrix (Coord m Bᶜ) (J × Coord m B) K :=
  Matrix.of fun v p => M ((split_equiv m B).symm (p.2,v)) p.1

omit [Fintype J] in
theorem contract_moveBlock (M : Matrix (FullIdx m) J K) (B : Finset (Fin d))
    (f : (i : B) → Fin (m i.val) → K) :
    LinearMap.toMatrix' (productContract (m := m) B f) * M =
      contractColumn (fun (a : Coord m B) => ∏ i : B, f i (a i)) (moveBlock B M) := by
  ext v j
  change ((LinearMap.toMatrix' (productContract (m := m) B f)).mulVec (fun i => M i j)) v = _
  rw [LinearMap.toMatrix'_mulVec, productContract_apply]
  rfl

theorem approximate_contract {η : ℝ} (M : Matrix (FullIdx m) J K) (B : Finset (Fin d))
    (h : ∃ Z, Matrix.rank Z ≤ k ∧ matrixSqF (moveBlock B M - Z) ≤ η)
    (f : (i : B) → Fin (m i.val) → K) (hf : ∀ i, ∑ a, ‖f i a‖ ^ 2 = 1) :
    ∃ Z, Matrix.rank Z ≤ k ∧
      matrixSqF (LinearMap.toMatrix' (productContract (m := m) B f) * M - Z) ≤ η := by
  obtain ⟨Z,hZ,herr⟩ := h
  let g := fun a : Coord m B => ∏ i : B, f i (a i)
  have hg : ∑ a, ‖g a‖ ^ 2 = 1 := by
    simp only [g, norm_prod, ← Finset.prod_pow]
    exact (Fintype.prod_sum (fun i a => ‖f i a‖ ^ 2)).symm.trans (by simp [hf])
  refine ⟨contractColumn g Z,(rank_contractColumn g Z).trans hZ,?_⟩
  rw [contract_moveBlock]
  have he : contractColumn g (moveBlock B M) - contractColumn g Z =
      contractColumn g (moveBlock B M - Z) := by
    ext
    simp [contractColumn, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  exact (matrixSqF_contractColumn g hg _).trans herr

/-- One step of the small-cut argument after isometric block compression.
The number of columns and the dimensions on the column side are arbitrary. -/
theorem compressed_small_sides {m : Fin (k+1) → ℕ} {c η : ℝ}
    (M : Matrix (FullIdx m) J K) (hm : ∀ i, m i ≤ k)
    (hc : 0 < c) (hl : BlockLowerBound K (k+1) 1 k c) (hη : 0 ≤ η)
    (ht : ∀ i : Fin (k+1), ∃ Z, Matrix.rank Z ≤ k ∧ matrixSqF (moveBlock {i} M - Z) ≤ η) :
    ∃ Z : Matrix (FullIdx m) J K, Z.rank ≤ k ∧
      c * matrixSqF (M - Z) ≤ 10 ^ (k ^ (k+1)) * η :=
  compressed_block_approx M hm hc hl hη (fun i => approximate_contract M {i} (ht i))

end SimApprox
end
end

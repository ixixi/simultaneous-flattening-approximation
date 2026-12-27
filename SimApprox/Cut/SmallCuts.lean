module

public import SimApprox.Cut.RowProjection
public import SimApprox.Corollaries

/-! # Small sides, Proposition 2.2

Regrouping, orthogonal compression, and decoding all preserve the relevant
rank bounds. The cost is uniform in the original dimensions. All errors
below are squared Frobenius errors.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {q k : ℕ} {b : Fin q → ℕ} {J K : Type} [RCLike K]

theorem matrixSqF_moveBlock [Fintype J] (B : Finset (Fin q))
    (M : Matrix (FullIdx b) J K) : matrixSqF (moveBlock B M) = matrixSqF M := by
  simp only [matrixSqF, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := FullIdx b))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  exact (sqF_eq_sum_flat B (M.col j)).symm

/-- One step on arbitrary row dimensions. Both the singleton cuts and
their relative complements can use different comparison arrays. -/
theorem grouped_small_sides [Fintype J] {b : Fin (k+1) → ℕ} {c η : ℝ}
    (M : Matrix (FullIdx b) J K)
    (hc : 0 < c) (hl : BlockLowerBound K (k+1) 1 k c) (hη : 0 ≤ η)
    (hs : ∀ i, ∃ Z : Matrix (FullIdx b) J K,
      (rowCut {i} Z).rank ≤ k ∧ matrixSqF (M-Z) ≤ η)
    (ht : ∀ i, ∃ Z : Matrix (FullIdx b) J K,
      (moveBlock {i} Z).rank ≤ k ∧ matrixSqF (M-Z) ≤ η) :
    ∃ A : Matrix (FullIdx b) J K, A.rank ≤ k ∧
      matrixSqF (M-A) ≤ 2 * (((k+1 : ℕ) : ℝ) + 10 ^ (k ^ (k+1)) / c) * η := by
  obtain ⟨m,D,hm,hD,he⟩ := compress_rows M hs
  let T := rowMap D
  have tests (i : Fin (k+1)) : ∃ Z, Matrix.rank Z ≤ k ∧
      matrixSqF (moveBlock {i} (Tᴴ * M) - Z) ≤ η := by
    obtain ⟨Z,hZ,herr⟩ := ht i
    refine ⟨moveBlock {i} (Tᴴ * Z),?_,?_⟩
    · unfold T
      rw [rowMap_adjoint]
      exact (rank_moveBlock_rowMap _ _ _).trans hZ
    change matrixSqF (moveBlock {i} (Tᴴ * M - Tᴴ * Z)) ≤ η
    rw [matrixSqF_moveBlock, ← Matrix.mul_sub]
    exact (matrixSqF_adjoint_frame T hD _).trans herr
  obtain ⟨Z,hZ,herr⟩ := compressed_small_sides (Tᴴ * M) hm hc hl hη tests
  refine ⟨T * Z,(Matrix.rank_mul_le_right _ _).trans hZ,?_⟩
  apply (matrixSqF_sub_le M (T * (Tᴴ * M)) (T * Z)).trans
  rw [← Matrix.mul_sub, matrixSqF_frame T hD]
  rw [mul_assoc (2 : ℝ) _ η, add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add he ?_) (by norm_num)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀' hc).mpr herr

/-- No bounded-dimension hypothesis on any input axis. -/
theorem block_estimate_of_lower {c : ℝ} (hc : 0 < c)
    (hl : BlockLowerBound K (k+1) 1 k c)
    {d : ℕ} {m : Fin d → ℕ} (X : Arr K m) :
    BlockEstimate k X (2 * (((k+1 : ℕ) : ℝ) + 10 ^ (k ^ (k+1)) / c)) := by
  intro S _ B hB hd _ η hη h
  obtain ⟨b,e,hcuts⟩ := regroup_cuts K m S B hB hd
  let J := Coord m Sᶜ
  let A : Arr K m → Matrix (FullIdx b) J K :=
    fun Y => (flat S Y).submatrix e (Equiv.refl _)
  have dist (Y : Arr K m) : matrixSqF (A X - A Y) = sqF (X - Y) := by
    exact (matrixSqF_reindex e (Equiv.refl J) (flat S X - flat S Y)).trans
      (sqF_sub_eq_sum_flat S X Y).symm
  have hleft (i : Fin (k+1)) : ∃ Z : Matrix (FullIdx b) J K,
      (rowCut {i} Z).rank ≤ k ∧ matrixSqF (A X-Z) ≤ η := by
    obtain ⟨Y,hr,he⟩ := (h i).1
    exact ⟨A Y,(hcuts Y i).1.trans hr,(dist Y).trans_le he⟩
  have hright (i : Fin (k+1)) : ∃ Z : Matrix (FullIdx b) J K,
      (moveBlock {i} Z).rank ≤ k ∧ matrixSqF (A X-Z) ≤ η := by
    obtain ⟨Y,hr,he⟩ := (h i).2
    exact ⟨A Y,(hcuts Y i).2.trans hr,(dist Y).trans_le he⟩
  obtain ⟨Z,hZ,herr⟩ := grouped_small_sides (A X) hc hl hη hleft hright
  let Y := (flatEquiv K m S).symm (Z.submatrix e.symm (Equiv.refl _))
  have hY : flat S Y = Z.submatrix e.symm (Equiv.refl _) := by
    exact (flatEquiv K m S).apply_symm_apply (Z.submatrix e.symm (Equiv.refl J))
  refine ⟨Y,?_,?_⟩
  · rw [hY, Matrix.rank_submatrix]
    exact hZ
  have hA : A Y = Z := by
    unfold A
    rw [hY]
    ext
    simp
  rwa [← dist, hA]

/-- The one-step constant works over both fields and all formats. -/
theorem uniform_block_estimate (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ {d : ℕ} {m : Fin d → ℕ} (X : Arr ℝ m), BlockEstimate k X C) ∧
      (∀ {d : ℕ} {m : Fin d → ℕ} (X : Arr ℂ m), BlockEstimate k X C) := by
  obtain ⟨c,hc,hr,hz⟩ := uniform_block (Nat.succ_pos k) 1 k
  exact ⟨_,by positivity,fun X => block_estimate_of_lower hc hr X,
    fun X => block_estimate_of_lower hc hz X⟩

/-- Proposition 2.2 in squared-error witness form for one scalar field. -/
theorem small_sides_field (K : Type) [RCLike K] (k : ℕ) (hk : 1 ≤ k) :
    ∃ p : ℕ, ∀ {d : ℕ}, 1 ≤ d → ∀ {m : Fin d → ℕ} (X : Arr K m) (η : ℝ),
      0 ≤ η → (∀ S, S.card ≤ k → CutBudget k X S η) → Cutwise k X ((d : ℝ)^p * η) := by
  obtain ⟨c,hc,hl⟩ := uniform_block_field K (Nat.succ_pos k) 1 k
  obtain ⟨p,hp⟩ := iterate_block_estimate k hk
    (2 * (((k+1 : ℕ) : ℝ) + 10 ^ (k ^ (k+1)) / c))
  exact ⟨p,fun {_} hd {_} X => hp hd X (block_estimate_of_lower hc hl X)⟩

/-- Proposition 2.2 with the same exponent for real and complex tensors. -/
theorem small_sides (k : ℕ) (hk : 1 ≤ k) :
    ∃ p : ℕ,
      (∀ {d : ℕ}, 1 ≤ d → ∀ {m : Fin d → ℕ} (X : Arr ℝ m) (η : ℝ),
        0 ≤ η → (∀ S, S.card ≤ k → CutBudget k X S η) → Cutwise k X ((d : ℝ)^p * η)) ∧
      (∀ {d : ℕ}, 1 ≤ d → ∀ {m : Fin d → ℕ} (X : Arr ℂ m) (η : ℝ),
        0 ≤ η → (∀ S, S.card ≤ k → CutBudget k X S η) → Cutwise k X ((d : ℝ)^p * η)) := by
  obtain ⟨C,_,hr,hz⟩ := uniform_block_estimate k
  obtain ⟨p,hp⟩ := iterate_block_estimate k hk C
  exact ⟨p,fun {_} hd {_} X => hp hd X (hr X),fun {_} hd {_} X => hp hd X (hz X)⟩

end SimApprox
end
end

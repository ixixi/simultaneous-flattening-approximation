module

public import SimApprox.Cut.BlockStep
public import SimApprox.Cut.RankDrop
public import SimApprox.Cut.UniformBlock

/-! # A one-step estimate with bounded row dimension

On every subspace of the image of dimension k+1 we ask for one contraction
bounded below there and admitting a rank-k comparison on the matrix. The
constant in the conclusion is independent of the column count. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [RCLike K]

/-- The target dimension and the comparison matrix can depend on the
chosen subspace. No estimate on the full operator norm of D is needed. -/
def CompressedTests (k : ℕ) (c η : ℝ) (M : Matrix I J K) : Prop :=
  ∀ W : Submodule K (I → K), W ≤ LinearMap.range M.mulVecLin →
    Module.finrank K W = k + 1 → ∃ (V : Type) (_ : Fintype V)
      (D : Matrix V I K) (Z : Matrix V J K),
      (∀ x ∈ W, c * (∑ i, ‖x i‖ ^ 2) ≤ ∑ a, ‖D.mulVec x a‖ ^ 2) ∧
      Z.rank ≤ k ∧ matrixSqF (D * M - Z) ≤ η

variable {M : Matrix I J K} {k N : ℕ} {c η : ℝ}

theorem CompressedTests.drop [DecidableEq J] (ht : CompressedTests k c η M)
    {u : J → K} (hu : ∑ j, ‖u j‖ ^ 2 = 1) :
    CompressedTests k c (4 * η) (M * dropLine u) := by
  intro W hw hd
  rw [mulVecLin_mul] at hw
  obtain ⟨V,f,D,Z,hD,hZ,he⟩ := ht W (hw.trans (LinearMap.range_comp_le_range _ _)) hd
  refine ⟨V,f,D,Z * dropLine u,hD,(rank_mul_le_left _ _).trans hZ,?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.sub_mul]
  exact (matrixSqF_dropLine_le _ hu).trans (by gcongr)

/-- Remove at most N directions. For the application N is at most k^(k+1).
The squared error is linear in the squared budget at the smaller cuts. -/
theorem compressed_rank_approx (hc : 0 < c) (hη : 0 ≤ η) (hN : M.rank ≤ N)
    (ht : CompressedTests k c η M) :
    ∃ A : Matrix I J K, A.rank ≤ k ∧ c * matrixSqF (M - A) ≤ 10 ^ N * η := by
  classical
  induction N generalizing M η with
  | zero =>
    refine ⟨M,hN.trans (Nat.zero_le k),?_⟩
    simpa [matrixSqF] using hη
  | succ N ih =>
    rcases le_or_gt M.rank k with h|h
    · refine ⟨M,h,?_⟩
      simpa [matrixSqF] using (show 0 ≤ (10:ℝ) ^ (N+1) * η by positivity)
    obtain ⟨u,hu,hv,he⟩ := exists_small_row_direction (c := c) (η := η) M h ht
    have hlt := rank_dropLine M hu hv
    obtain ⟨A,hA,ha⟩ := ih (M := M * dropLine u) (η := 4 * η)
      (by positivity) (by omega) (ht.drop hu)
    refine ⟨A,hA,?_⟩
    have hb := matrixSqF_sub_le M (M * dropLine u) A
    rw [matrixSqF_dropLine_error M hu] at hb
    have hpow := mul_le_mul_of_nonneg_right (one_le_pow₀ (show (1:ℝ) ≤ 10 by norm_num) (n := N)) hη
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hb hc.le, he, ha, hpow]

/-- The compressed row space has k+1 factors, each of dimension at most k.
The rank bound on the comparison matrix for a contracted block is allowed
to use a different witness for every unit functional. -/
theorem compressed_block_approx {m : Fin (k+1) → ℕ}
    (M : Matrix (FullIdx m) J K) (hm : ∀ i, m i ≤ k)
    (hc : 0 < c) (hl : BlockLowerBound K (k+1) 1 k c) (hη : 0 ≤ η)
    (ht : ∀ i : Fin (k+1), ∀ f : (j : ({i} : Finset (Fin (k+1)))) → Fin (m j.val) → K,
      (∀ j, ∑ a, ‖f j a‖ ^ 2 = 1) →
      ∃ Z : Matrix (Coord m ({i} : Finset (Fin (k+1)))ᶜ) J K, Z.rank ≤ k ∧
        matrixSqF (LinearMap.toMatrix' (productContract (m := m) {i} f) * M - Z) ≤ η) :
    ∃ A : Matrix (FullIdx m) J K, A.rank ≤ k ∧
      c * matrixSqF (M - A) ≤ 10 ^ (k ^ (k+1)) * η := by
  have hn : M.rank ≤ k ^ (k+1) := by
    refine M.rank_le_card_height.trans ?_
    simp only [FullIdx, Fintype.card_pi, Fintype.card_fin]
    exact (Finset.prod_le_prod (fun i _ => hm i)).trans_eq (by simp)
  apply compressed_rank_approx hc hη hn
  intro W _ hd
  obtain ⟨i,f,hf,hi⟩ := hl _ m (fun i => {i})
    (fun i j hij => by simpa using hij) (fun i => by simp) (fun _ j _ => hm j) W hd
  obtain ⟨Z,hZ,he⟩ := ht i f hf
  refine ⟨_,_,_,Z,?_,hZ,he⟩
  intro x hx
  simpa only [LinearMap.toMatrix'_mulVec, sqF] using hi x hx

end SimApprox
end
end

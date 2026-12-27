module

public import SimApprox.Supplement.CapIntersection

/-! # Contractions within one side of a cut

A linear map on the block S acts on each copy of its row space
inside a larger block B. Transporting a rank witness by this same map
preserves its rank bound and, for a contraction, its error budget. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {d : ℕ} {m : Fin d → ℕ} {F : Type} [RCLike F]

/-- Acting on a subblock of the row axes cannot increase rank. -/
theorem rank_flat_of_blockMap_le {S B : Finset (Fin d)} (hSB : S ⊆ B)
    (D : Matrix (Coord m S) (Coord m S) F) {X Y : Arr F m}
    (h : flat S Y = D * flat S X) : (flat B Y).rank ≤ (flat B X).rank := by
  have aux : ∀ T : Finset (Fin d), S ∩ B = T →
      ∀ E : Matrix (Coord m T) (Coord m T) F, flat T Y = E * flat T X →
        (flat B Y).rank ≤ (flat B X).rank := by
    rintro _ rfl E he
    obtain ⟨e, hr⟩ := four_blocks_eq (F := F) m S B
    rw [← (hr Y).2, ← (hr X).2, he]
    exact rank_crossB_mul E ((flat (S ∩ B) X).submatrix (Equiv.refl _) e)
  exact aux S (Finset.inter_eq_left.mpr hSB) D h

/-- Acting on S by a contraction cannot increase the error of the
best rank-n approximation on any cut containing S. -/
theorem cutError_of_blockMap_le {S B : Finset (Fin d)} (hSB : S ⊆ B)
    (D : Matrix (Coord m S) (Coord m S) F)
    (hD : ∀ x : Coord m S → F, (∑ i, ‖D.mulVec x i‖ ^ 2) ≤ ∑ i, ‖x i‖ ^ 2)
    {X Y : Arr F m} (h : flat S Y = D * flat S X) (n : ℕ) :
    cutError n Y B ≤ cutError n X B := by
  apply le_of_sq_le_sq _ (cutError_nonneg n X B)
  obtain ⟨Z, hz, he⟩ := cutBudget_iff.mpr (le_refl (cutError n X B ^ 2))
  let W := (flatEquiv F m S).symm (D * flat S Z)
  have hw : flat S W = D * flat S Z := (flatEquiv F m S).apply_symm_apply (D * flat S Z)
  apply cutBudget_iff.mp
  refine ⟨W, (rank_flat_of_blockMap_le hSB D hw).trans hz, ?_⟩
  apply le_trans _ he
  rw [sqF_sub_eq_sum_flat S, sqF_sub_eq_sum_flat S, h, hw]
  change matrixSqF (D * flat S X - D * flat S Z) ≤ matrixSqF (flat S X - flat S Z)
  rw [← Matrix.mul_sub]
  exact matrixSqF_mul_contractive D hD _

end SimApprox
end
end

module

public import SimApprox.Supplement.BlockAction

/-! # Capping inside an array

Choose the height at the first discarded singular value, restore the
index type of the rows, and reshape into the given format. The norm
of the capped array dominates the original tail.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {F : Type} [RCLike F] {d : ℕ} {m : Fin d → ℕ}

theorem cap_tensor (X : Arr F m) (S : Finset (Fin d)) (n : ℕ) :
    let s := singularValue (flat S X) n
    ∃ (Y : Arr F m) (e : Fin (Fintype.card (Coord m S)) ≃ Coord m S),
      let M := (flat S Y).submatrix e (Equiv.refl _)
      M * Mᴴ = diagonal (fun i => ((min (singularSq (flat S X) i) (s^2) : ℝ) : F)) ∧
      cutError n X S ≤ Real.sqrt (sqF Y) ∧
      ∀ B, S ⊆ B → cutError n Y B ≤ cutError n X B := by
  intro s
  let e : Fin (Fintype.card (Coord m S)) ≃ Coord m S := Fintype.equivOfCardEq (Fintype.card_fin _)
  obtain ⟨D,hD,hd⟩ := cap_rows (flat S X) s (singularValue_nonneg _ _)
  let P := D.submatrix e.symm (Equiv.refl _)
  let Y := (flatEquiv F m S).symm (P * flat S X)
  have hY : flat S Y = P * flat S X := (flatEquiv F m S).apply_symm_apply (P * flat S X)
  have hp (x : Coord m S → F) :
      (∑ i, ‖P.mulVec x i‖ ^ 2) ≤ ∑ i, ‖x i‖ ^ 2 := by
    exact (e.symm.sum_comp (fun i => ‖D.mulVec x i‖ ^ 2)).trans_le (hD x)
  have hM : (flat S Y).submatrix e (Equiv.refl _) = D * flat S X := by
    rw [hY]
    ext i j
    simp [Matrix.mul_apply,P]
  refine ⟨Y,e,?_,?_,fun B hB => cutError_of_blockMap_le hB P hp hY n⟩
  · rw [hM]
    exact hd
  have hs : sqF Y = matrixSqF (D * flat S X) := by
    rw [← hM,matrixSqF_reindex,matrixSqF,← sqF_eq_sum_flat]
  rw [hs,cutError_singular_tail,matrixSqF]
  apply Real.sqrt_le_sqrt
  refine le_trans (Finset.sum_le_sum ?_)
    (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro i hi
  rw [diagonal_row_energy _ hd,← singularValue_sq]
  exact le_min le_rfl (pow_le_pow_left₀ (singularValue_nonneg _ _)
    (singularValue_antitone _ (Finset.mem_filter.mp hi).2) 2)

end SimApprox
end
end

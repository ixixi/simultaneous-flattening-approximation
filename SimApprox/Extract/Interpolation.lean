module

public import SimApprox.Extract.Selection
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Uniform interpolation by a pivot minor -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Finset

variable {ι α β F : Type} [NormedField F] {k : ℕ}
  {M δ ε : ℝ} {A : Matrix α β F} {u : Fin k → α} {c : Fin k → β}

theorem det_entry_bound (T : Matrix (Fin k) (Fin k) F)
    (h : ∀ i j, ‖T i j‖ ≤ M) :
    ‖T.det‖ ≤ Fintype.card (Equiv.Perm (Fin k)) * M ^ k := by
  rw [det_apply']
  refine (norm_sum_le _ _).trans ?_
  suffices ∀ σ : Equiv.Perm (Fin k),
      ‖(↑(↑(Equiv.Perm.sign σ) : ℤ) : F) * ∏ i, T (σ i) i‖ ≤ M ^ k by
    exact (sum_le_sum (fun σ _ => this σ)).trans_eq (by simp)
  intro σ
  have hp : ∏ i, ‖T (σ i) i‖ ≤ M ^ k := by
    exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h (σ i) i)).trans_eq (by simp)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;>
    simp [hs,norm_prod,hp]

def pivotCoeff (A : Matrix α β F) (u : Fin k → α) (c : Fin k → β) (v : β) : Fin k → F :=
  (A.submatrix u c)⁻¹ *ᵥ (fun i => A (u i) v)

theorem pivotCoeff_bound (hM : ∀ i v, ‖A i v‖ ≤ M)
    (hδ : 0 < δ) (hp : δ ≤ ‖(A.submatrix u c).det‖) (v : β) (i : Fin k) :
    ‖pivotCoeff A u c v i‖ ≤ (Fintype.card (Equiv.Perm (Fin k)) * M ^ k) * δ⁻¹ := by
  rw [pivotCoeff,Matrix.inv_def,smul_mulVec,← cramer_eq_adjugate_mulVec,Pi.smul_apply,
    cramer_apply,smul_eq_mul,Ring.inverse_eq_inv,norm_mul,norm_inv,mul_comm]
  refine mul_le_mul (det_entry_bound _ ?_) (by simpa [one_div] using one_div_le_one_div_of_le hδ hp) (by positivity) ?_
  · intro x y
    rw [updateCol_apply]
    split <;> exact hM _ _
  · have hm := (norm_nonneg _).trans (hM (u i) v)
    positivity

theorem pivotCoeff_error {site : β → Finset ι} {E : Finset ι}
    (hm : MinorBudget A site E (k+1) ε)
    (hδ : 0 < δ) (hp : δ ≤ ‖(A.submatrix u c).det‖)
    (hc : ∀ i, Disjoint (site (c i)) E) {v : β} (hv : Disjoint (site v) E) (x : α) :
    ‖A x v - ∑ i, A x (c i) * pivotCoeff A u c v i‖ ≤ ε * δ⁻¹ := by
  let P := A.submatrix u c
  have hP : P.det ≠ 0 := norm_pos_iff.mp (hδ.trans_le hp)
  let := invertibleOfIsUnitDet P (isUnit_iff_ne_zero.mpr hP)
  let b : Fin k ⊕ Unit → β := Sum.elim c (fun _ => v)
  let a : Fin k ⊕ Unit → α := Sum.elim u (fun _ => x)
  let e : Fin (k+1) ≃ Fin k ⊕ Unit := Fintype.equivOfCardEq (by simp)
  have hz := hm (a ∘ e) (b ∘ e) (by
    intro i
    simp only [Function.comp_apply]
    cases e i with
    | inl j => exact hc j
    | inr _ => exact hv)
  let B : Matrix (Fin k) Unit F := of fun i _ => A (u i) v
  let C : Matrix Unit (Fin k) F := of fun _ i => A x (c i)
  let D : Matrix Unit Unit F := of fun _ _ => A x v
  have he : A.submatrix a b = fromBlocks P B C D := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [← submatrix_submatrix, det_submatrix_equiv_self, he, det_fromBlocks₁₁,
    invOf_eq_nonsing_inv,det_unique (n := Unit),Matrix.sub_apply,Matrix.mul_assoc,norm_mul] at hz
  rw [← div_eq_mul_inv,le_div_iff₀ hδ,mul_comm]
  exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans hz

end SimApprox
end
end

module

public import SimApprox.Extract.SliceGenerators

/-! # Acting on the original tensor by the chosen slice bases -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Finset

variable {F : Type} [RCLike F] {n q d r : ℕ} {P : Finset (Fin d)}
  (e : Fin q ≃ ↥Pᶜ) (D : Fin q → Matrix (Fin n) (Fin n) F)

/-- The axes in P stay fixed. The remaining axes use the fitted bases. -/
def extendAxes (i : Fin d) : Matrix (Fin n) (Fin n) F :=
  if h : i ∈ P then 1 else D (e.symm ⟨i,mem_compl.mpr h⟩)

theorem extendAxes_compl (i : Fin q) : extendAxes e D (e i).val = D i := by
  rw [extendAxes,dite_eq_right (mem_compl.mp (e i).property)]
  exact congrArg D (e.symm_apply_apply i)

theorem extendAxes_frame (h : ∀ i, (D i)ᴴ * D i = 1) :
    let R := rowMap (b := fun _ => n) (c := fun _ => n) (extendAxes e D)
    Rᴴ * R = 1 := by
  apply rowMap_frame
  intro i
  unfold extendAxes
  split
  · simp
  exact h _

theorem extendAxes_fixed :
    blockMap (m := fun _ => n) (m' := fun _ => n) (extendAxes e D) P = 1 := by
  ext x y
  simp only [blockMap,Matrix.of_apply,extendAxes,dite_eq_left (Subtype.property _),
    Matrix.one_apply,Fintype.prod_ite_zero,Finset.prod_const_one,← funext_iff]

theorem extendAxes_active :
    let R := blockMap (m := fun _ => n) (m' := fun _ => n) (extendAxes e D) Pᶜ
    (R.submatrix (complementCoordinates n e) (complementCoordinates n e)) =
      rowMap (b := fun _ => n) (c := fun _ => n) D := by
  intro R
  ext x y
  unfold R blockMap rowMap
  rw [submatrix_apply,Matrix.of_apply,Matrix.of_apply,← e.prod_comp]
  apply prod_congr rfl
  intro i _
  rw [extendAxes_compl]
  change D i (x (e.symm (e i))) (y (e.symm (e i))) = _
  rw [e.symm_apply_apply]

theorem referenceRows_change (X : Arr F (fun _ : Fin d => n)) :
    referenceRows e (mapAxes (extendAxes e D) X) =
      rowMap (b := fun _ => n) (c := fun _ => n) D * referenceRows e X := by
  rw [referenceRows,flat_mapAxes,extendAxes_fixed,Matrix.one_mul,transpose_mul,
    transpose_transpose,← submatrix_mul_equiv _ _ _ (complementCoordinates n e),
    extendAxes_active]
  rfl

namespace SliceStage
variable {X : Arr F (fun _ : Fin d => n)} {a₀ : Fin n} {γ c R ε : ℝ}
  (Y : SliceStage X r a₀ γ c R ε)

def changed : Arr F (fun _ : Fin d => n) := mapAxes (extendAxes Y.e Y.D) X

theorem changed_rows : referenceRows Y.e Y.changed = rowMap Y.D * Y.U * Y.Lᵀ := by
  rw [changed,referenceRows_change,Y.factor,Matrix.mul_assoc]

theorem changed_cutwise {η : ℝ} (hx : Cutwise r X η) : Cutwise r Y.changed η :=
  (cutwise_frame_iff _ (extendAxes_frame Y.e Y.D Y.unitary) _ _ _).mpr hx

theorem recover {W : Arr F (fun _ : Fin d => n)} (hw : AllCuts r W) (hr : r ≤ n) :
    ∃ V, AllCuts n V ∧ sqF (X - V) ≤ sqF (Y.changed - W) := by
  let A := extendAxes Y.e Y.D
  refine ⟨mapAxes (m' := fun _ => n) (fun i => (A i)ᴴ) W,
    fun S => (rank_flat_mapAxes _ S W).trans ((hw S).trans hr),?_⟩
  have h := sqF_mapAxes_adjoint A (extendAxes_frame Y.e Y.D Y.unitary) Y.changed W
  rwa [changed,mapAxes_frame_left _ (extendAxes_frame Y.e Y.D Y.unitary)] at h

end SliceStage
end SimApprox
end
end

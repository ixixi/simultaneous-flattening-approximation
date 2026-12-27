module

public import SimApprox.Core.Readout
public import SimApprox.Cut.AxisMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Orthogonal projection onto the column space of a cut witness

The input X is held fixed while a sequence of projections changes Y.
Projecting Y costs at most the squared error of a witness for X. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {K I J : Type} [RCLike K] [Fintype I] [Fintype J]

private theorem projection_step {H : Type} [NormedAddCommGroup H] [InnerProductSpace K H]
    (W : Submodule K H) [W.HasOrthogonalProjection] (x y z : H) (hz : z ∈ W) :
    ‖x - W.starProjection y‖ ^ 2 ≤ ‖x - z‖ ^ 2 + ‖x - y‖ ^ 2 := by
  have hp (v : H) (hv : v ∈ W) :
      ‖x - v‖ ^ 2 = ‖x - W.starProjection x‖ ^ 2 + ‖W.starProjection x - v‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (Submodule.starProjection_inner_eq_zero x _ (W.sub_mem (W.starProjection_apply_mem x) hv))
    rw [sub_add_sub_cancel] at h
    simpa only [sq] using h
  rw [hp _ (W.starProjection_apply_mem y), hp z hz, ← map_sub]
  exact add_le_add (le_add_of_nonneg_right (sq_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le _) 2)

/-- The matrix P has the same row format as the witness and is chosen
before either the input X or the current approximation Y. -/
theorem exists_column_projection (Z : Matrix I J K) :
    ∃ P : Matrix I I K, P.rank ≤ Z.rank ∧
      ∀ X Y : Matrix I J K,
        matrixSqF (X - P * Y) ≤ matrixSqF (X - Z) + matrixSqF (X - Y) := by
  classical
  let e := (EuclideanSpace.equiv I K).symm.toLinearEquiv
  let W := LinearMap.range Z.mulVecLin
  let U := W.map e.toLinearMap
  let L := e.symm.toLinearMap.comp (U.starProjection.toLinearMap.comp e.toLinearMap)
  let P := LinearMap.toMatrix' L
  have hP (x : I → K) : e (P *ᵥ x) = U.starProjection (e x) := by
    rw [show P = LinearMap.toMatrix' L from rfl, LinearMap.toMatrix'_mulVec]
    exact e.apply_symm_apply _
  refine ⟨P,?_,?_⟩
  · rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin]
    apply Submodule.finrank_mono
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,he⟩ := U.starProjection_apply_mem (e x)
    have he' : e y = e (P *ᵥ x) := he.trans (hP x).symm
    change P *ᵥ x ∈ W
    exact e.injective he' ▸ hy
  intro X Y
  have he (A B : Matrix I J K) :
      matrixSqF (A - B) = ∑ j, ‖e (A.col j) - e (B.col j)‖ ^ 2 := by
    unfold matrixSqF
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  rw [he, he, he, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hz : Z.col j ∈ W := ⟨Pi.single j 1, Z.mulVec_single_one j⟩
  have hcol : (P * Y).col j = P *ᵥ Y.col j := rfl
  rw [hcol, hP]
  exact projection_step U _ _ _ ⟨Z.col j,hz,rfl⟩

end SimApprox
end
end

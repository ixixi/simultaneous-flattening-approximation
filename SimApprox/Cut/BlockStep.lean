module

public import SimApprox.Core.Readout

/-! # Finding a small direction in the row space

Work on a (k+1)-dimensional subspace of the range of the adjoint. The
restriction of M is injective there. The low-rank witness after contraction
has a nontrivial kernel on the same subspace, which supplies a direction
for a rank reduction without using a singular value decomposition.
-/

@[expose] public section
noncomputable section
namespace SimApprox

open scoped ComplexOrder

variable {I J K : Type} [Fintype I] [Fintype J]

/-- The Frobenius bound for one vector, in squared coordinate norms. -/
theorem mulVec_sq_le_matrixSqF [NormedField K] (A : Matrix I J K) (u : J → K) :
    (∑ i, ‖A.mulVec u i‖ ^ 2) ≤ matrixSqF A * ∑ j, ‖u j‖ ^ 2 := by
  have h := matrixSqF_mul_le A (Matrix.replicateCol Unit u)
  rw [← Matrix.replicateCol_mulVec] at h
  simpa [matrixSqF] using h

variable [RCLike K] {k : ℕ} {c η : ℝ}

private theorem normalize_direction (x : J → K) (hx : x ≠ 0) :
    ∃ a : K, ∑ j, ‖(a • x) j‖ ^ 2 = 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have h : 0 < ∑ j, ‖x j‖ ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨j, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hj)⟩
  refine ⟨(RCLike.ofReal (Real.sqrt (∑ j, ‖x j‖ ^ 2)))⁻¹, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, norm_inv,
    RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt h.le,
    inv_mul_cancel₀ h.ne']

/-- Suppose each (k+1)-plane in the image admits a contraction with a
lower bound on that plane and a rank-at-most-k witness after contraction.
Then some unit vector in the range of the adjoint has small image. The
contraction, its codomain, and the witness may all depend on the plane. -/
theorem exists_small_row_direction (M : Matrix I J K) (hr : k < M.rank)
    (h : ∀ W : Submodule K (I → K), W ≤ LinearMap.range M.mulVecLin →
      Module.finrank K W = k + 1 →
      ∃ (V : Type) (_ : Fintype V) (D : Matrix V I K) (Z : Matrix V J K),
        (∀ x ∈ W, c * (∑ i, ‖x i‖ ^ 2) ≤ ∑ a, ‖D.mulVec x a‖ ^ 2) ∧
        Z.rank ≤ k ∧ matrixSqF (D * M - Z) ≤ η) :
    ∃ u : J → K, (∑ j, ‖u j‖ ^ 2) = 1 ∧ (∃ v : I → K, u = M.conjTranspose.mulVec v) ∧
      c * (∑ i, ‖M.mulVec u i‖ ^ 2) ≤ η := by
  let R := LinearMap.range M.conjTranspose.mulVecLin
  have hd : k + 1 ≤ Module.finrank K R := by
    rw [show Module.finrank K R = M.rank from
      M.conjTranspose.finrank_range_mulVecLin.trans M.rank_conjTranspose]
    exact hr
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hd
  let P := Submodule.span K (Set.range f)
  have hP : Module.finrank K P = k + 1 := (finrank_span_eq_card hf).trans (Fintype.card_fin _)
  let E := R.subtype.comp P.subtype
  have hE : Function.Injective E := R.subtype_injective.comp P.subtype_injective
  let L := M.mulVecLin.comp E
  have hL : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp y.val.property
    change M.conjTranspose.mulVec v = E y at hv
    change M.mulVec (E y) = 0 at hy
    rw [← hv, Matrix.mulVec_mulVec] at hy
    apply hE
    rw [map_zero, ← hv]
    exact (M.self_mul_conjTranspose_mulVec_eq_zero v).mp hy
  obtain ⟨V, instV, D, Z, hD, hZ, hη⟩ := h L.range (LinearMap.range_comp_le_range _ _)
    ((LinearMap.finrank_range_of_inj hL).trans hP)
  let A := Z.mulVecLin.rangeRestrict.comp E
  have hdim : Module.finrank K Z.mulVecLin.range < Module.finrank K P := by
    rw [hP, Z.finrank_range_mulVecLin]
    exact Nat.lt_succ_of_le hZ
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (K := K) (V := P)
      (V₂ := Z.mulVecLin.range) (f := A) hdim)
  have hz : Z.mulVec (E y) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hy)
  obtain ⟨a, ha⟩ := normalize_direction (E y) ((map_ne_zero_iff _ hE).mpr hy0)
  let u := a • E y
  have hu : Z.mulVec u = 0 := by simp only [u, Matrix.mulVec_smul, hz, smul_zero]
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp y.val.property
  refine ⟨u, ha, ⟨a • v, ?_⟩, ?_⟩
  · exact (congrArg (a • ·) hv.symm).trans (Matrix.mulVec_smul _ _ _).symm
  have hmem : M.mulVec u ∈ L.range := by
    refine ⟨a • y, ?_⟩
    rw [map_smul]
    exact (M.mulVec_smul a (E y)).symm
  have hbound := mulVec_sq_le_matrixSqF (D * M - Z) u
  rw [show (∑ j, ‖u j‖ ^ 2) = 1 from ha, mul_one, Matrix.sub_mulVec, hu, sub_zero,
    ← Matrix.mulVec_mulVec] at hbound
  exact (hD _ hmem).trans (hbound.trans hη)

end SimApprox
end
end

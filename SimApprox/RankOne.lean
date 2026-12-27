module

public import SimApprox.Cut.Local
public import SimApprox.Core.Minors

/-! # The simultaneous theorem for rank one

The singleton cuts suffice. The same proof applies to all formats and to
both fields with N = K = 1. It also allows a distinct budget per axis. -/

@[expose] public section
noncomputable section
namespace SimApprox

variable {K : Type} {d : ℕ} {m : Fin d → ℕ}

/-- Every two by two minor of the product matrix vanishes, because it
vanishes factor by factor. This includes the empty block. -/
theorem rank_blockMap_one [Field K]
    (A : (i : Fin d) → Matrix (Fin (m i)) (Fin (m i)) K)
    (h : ∀ i, (A i).rank ≤ 1) (S : Finset (Fin d)) : (blockMap A S).rank ≤ 1 := by
  apply (rank_le_iff_minors _ 1).mpr
  intro u v
  rw [Matrix.det_fin_two, sub_eq_zero]
  simp only [Matrix.submatrix_apply, blockMap, Matrix.of_apply, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hi := (rank_le_iff_minors _ 1).mp (h i.val) (fun j => u j i) (fun j => v j i)
  rw [Matrix.det_fin_two, sub_eq_zero] at hi
  exact hi

variable [RCLike K]

/-- A single exact tensor, without a unit-norm assumption on X. -/
theorem simultaneous_rank_one {X : Arr K m} (η : Fin d → ℝ)
    (h : ∀ i : Fin d, ∃ Z : Arr K m, (flat {i} Z).rank ≤ 1 ∧ sqF (X - Z) ≤ η i) :
    ∃ Y : Arr K m, AllCuts 1 Y ∧ sqF (X - Y) ≤ ∑ i, η i := by
  obtain ⟨A,hA,he⟩ := project_axes η h Finset.univ
  refine ⟨mapAxes A X,fun S => ?_,he⟩
  rw [flat_mapAxes]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans
    (rank_blockMap_one A (fun i => hA i (Finset.mem_univ _)) S))

theorem rank_one_field (K : Type) [RCLike K] : FieldClaim K 1 1 1 := by
  intro d _ m _ X _ η _ h
  obtain ⟨Y,hY,he⟩ := simultaneous_rank_one (X := X) (fun _ => η) (fun i => h {i})
  exact ⟨Y,hY,by simpa using he⟩

/-- Equation (2) for n = 1 with explicit common constants. -/
theorem rank_one_real_complex : FieldClaim ℝ 1 1 1 ∧ FieldClaim ℂ 1 1 1 :=
  ⟨rank_one_field ℝ, rank_one_field ℂ⟩

end SimApprox
end
end

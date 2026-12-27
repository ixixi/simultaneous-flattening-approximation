module

public import SimApprox.Supplement.FourBlocks
public import SimApprox.Supplement.CrossMap
public import SimApprox.Supplement.CrossBound
public import SimApprox.Supplement.Intersection
public import SimApprox.Singular.Cap

/-! # Intersecting two cuts, Lemma S2.1

Cap in a sorted row basis of the intersection. This changes only the
first index of the four-block form. Both original approximants can be
transported by the same contraction, without increasing either rank.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {I J K L F : Type} [RCLike F]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem crossA_budget {R : Type} [Fintype R] (D : Matrix R I F)
    (hD : ∀ x : I → F, (∑ i, ‖D.mulVec x i‖ ^ 2) ≤ ∑ i, ‖x i‖ ^ 2)
    (X Y : Matrix I (K × (J × L)) F) :
    matrixSqF (crossA (D * X) - crossA (D * Y)) ≤ matrixSqF (X-Y) := by
  change matrixSqF (crossA (D * X - D * Y)) ≤ _
  rw [matrixSqF_crossA,← Matrix.mul_sub]
  exact matrixSqF_mul_contractive D hD _

theorem crossB_budget {R : Type} [Fintype R] (D : Matrix R I F)
    (hD : ∀ x : I → F, (∑ i, ‖D.mulVec x i‖ ^ 2) ≤ ∑ i, ‖x i‖ ^ 2)
    (X Y : Matrix I (K × (J × L)) F) :
    matrixSqF (crossB (D * X) - crossB (D * Y)) ≤ matrixSqF (X-Y) := by
  change matrixSqF (crossB (D * X - D * Y)) ≤ _
  rw [matrixSqF_crossB,← Matrix.mul_sub]
  exact matrixSqF_mul_contractive D hD _

private theorem absorb_cap {a b s t : ℝ} {u v : ℕ} (ht : 0 ≤ t)
    (h : ((4*u*v : ℕ) : ℝ) * s^2 ≤ t)
    (hc : Real.sqrt t ≤ a + b + Real.sqrt ((u : ℝ) * v) * s) :
    t ≤ (2 * (a + b))^2 := by
  have he : 2 * (Real.sqrt ((u : ℝ) * v) * s) ≤ Real.sqrt t := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt ht, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    push_cast at h
    linarith only [h]
  calc
    t = Real.sqrt t ^ 2 := (Real.sq_sqrt ht).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith only [he,hc]) 2

variable {d : ℕ} {m : Fin d → ℕ}

theorem reindexed_cut_budget {R : Type} [Fintype R] (X : Arr F m)
    (T : Finset (Fin d)) (e : R ≃ Coord m Tᶜ) {k : ℕ} {η : ℝ}
    (Y : Matrix (Coord m T) R F) (hy : Y.rank ≤ k)
    (he : matrixSqF ((flat T X).submatrix (Equiv.refl _) e - Y) ≤ η) :
    CutBudget k X T η := by
  let A := Y.submatrix (Equiv.refl _) e.symm
  have hA : A.submatrix (Equiv.refl _) e = Y := by ext; simp [A]
  let Z := (flatEquiv F m T).symm A
  have hZ : flat T Z = A := (flatEquiv F m T).apply_symm_apply A
  refine ⟨Z,?_,?_⟩
  · rw [hZ]
    exact (Matrix.rank_submatrix_le _ _ _).trans hy
  have hd := matrixSqF_reindex (Equiv.refl _) e (flat T X - A)
  change matrixSqF ((flat T X).submatrix (Equiv.refl _) e - A.submatrix (Equiv.refl _) e) = _ at hd
  rw [hA] at hd
  rw [sqF_sub_eq_sum_flat T,hZ]
  exact hd.symm.trans_le he

/-- The two frame widths enter symmetrically. This gives the smaller
rank budget 4uv before relaxing it to the one used in the supplement. -/
theorem intersection_linear (X : Arr F m) (A B : Finset (Fin d)) (u v : ℕ) :
    cutError (4*u*v) X (A ∩ B) ≤ 2 * (cutError u X A + cutError v X B) := by
  classical
  obtain ⟨e,hr⟩ := four_blocks (F := F) m A B
  let M := fun Y : Arr F m => (flat (A ∩ B) Y).submatrix (Equiv.refl _) e
  have hM (Y : Arr F m) : matrixSqF (M X - M Y) = sqF (X-Y) :=
    (matrixSqF_reindex (Equiv.refl _) e (flat (A ∩ B) X - flat (A ∩ B) Y)).trans
      (sqF_sub_eq_sum_flat _ _ _).symm
  obtain ⟨s,D,hs,hD,hop,ht,Y,hY,he⟩ := matrix_cap (M X) (4*u*v)
  obtain ⟨P,hP,hp⟩ := cutBudget_iff.mpr (le_refl (cutError u X A ^ 2))
  obtain ⟨Q,hQ,hq⟩ := cutBudget_iff.mpr (le_refl (cutError v X B ^ 2))
  have ha := cutError_nonneg u X A
  have hb := cutError_nonneg v X B
  have hc := cross_bound_sqrt (u := u) (v := v) (D * M X) hs ha hb hop
    ⟨crossA (D * M P), (rank_crossA_mul _ _).trans ((hr P).1.trans hP),
      (crossA_budget D hD (M X) (M P)).trans ((hM P).trans_le hp)⟩
    ⟨crossB (D * M Q), (rank_crossB_mul _ _).trans ((hr Q).2.trans hQ),
      (crossB_budget D hD (M X) (M Q)).trans ((hM Q).trans_le hq)⟩
  apply le_of_sq_le_sq _ (by positivity)
  exact cutBudget_iff.mp (reindexed_cut_budget X (A ∩ B) e Y hY
    (he.trans (absorb_cap (matrixSqF_nonneg _) ht hc)))

/-- Lemma S2.1 with the rank budget of the printed recurrence. -/
theorem cap_intersection (X : Arr F m) : IntersectionBound X := by
  intro A B u v _ _
  apply (cutError_antitone X (A ∩ B) ?_).trans (intersection_linear X A B u v)
  exact Nat.mul_le_mul_left _ (by nlinarith : v ≤ v^2)

end SimApprox
end
end

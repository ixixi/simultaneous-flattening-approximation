module

public import SimApprox.Supplement.Cross
public import SimApprox.Cut.Isometry

/-! # Intersecting two approximate rank constraints

Use a left frame on the first cut and a right frame on the second.
After fixing a column of the left frame, regroup the contraction into
a product of two matrices. The adjoint of the right frame contracts
the first factor. The squared norm of the second factor is its width. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {I J K L F : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [RCLike F]
    {s a b : ℝ} {p q u v : ℕ}

private theorem cross_triangle (A B : Matrix I J F) :
    Real.sqrt (matrixSqF A) ≤ Real.sqrt (matrixSqF (A - B)) + Real.sqrt (matrixSqF B) := by
  let e (M : Matrix I J F) : EuclideanSpace F (I × J) :=
    WithLp.toLp 2 fun x => M x.1 x.2
  have he (M : Matrix I J F) : Real.sqrt (matrixSqF M) = ‖e M‖ := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    rfl
  rw [he, he, he, show e (A - B) = e A - e B from rfl]
  simpa only [sub_add_cancel] using norm_add_le (e A - e B) (e B)

private theorem cross_frame_size (D : Matrix I (Fin p) F) (hd : Dᴴ * D = 1) :
    matrixSqF D = p := by
  have h := matrixSqF_frame D hd (1 : Matrix (Fin p) (Fin p) F)
  rw [Matrix.mul_one] at h
  rw [h]
  simp [matrixSqF, Matrix.one_apply, apply_ite norm, ite_pow]

private theorem cross_project (A : Matrix I J F)
    (ha : ∃ Y, Y.rank ≤ u ∧ matrixSqF (A - Y) ≤ a ^ 2) :
    ∃ (r : ℕ) (D : Matrix I (Fin r) F), r ≤ u ∧ Dᴴ * D = 1 ∧
      matrixSqF (A - D * (Dᴴ * A)) ≤ a ^ 2 := by
  obtain ⟨Y, hr, he⟩ := ha
  obtain ⟨r, D, hr', hd, hfix⟩ := exists_column_frame Y
  refine ⟨r, D, hr'.trans hr, hd, ?_⟩
  have hp : D * Dᴴ * (D * Dᴴ) = D * Dᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ, hd, Matrix.one_mul]
  have h := matrixSqF_projection_step _ (by simp) hp A A Y hfix
  rw [Matrix.mul_assoc, sub_self, show matrixSqF (0 : Matrix I J F) = 0 by simp [matrixSqF],
    add_zero] at h
  exact h.trans he

private def fromCrossB (Z : Matrix (J × L) (I × K) F) : Matrix (I × J) (K × L) F :=
  Matrix.of fun x y => Z (x.2, y.2) (x.1, y.1)

private theorem fromCrossB_sqF (Z : Matrix (J × L) (I × K) F) :
    matrixSqF (fromCrossB Z) = matrixSqF Z := by
  let e : ((I × J) × (K × L)) ≃ ((J × L) × (I × K)) :=
    ⟨fun p => ((p.1.2,p.2.2),(p.1.1,p.2.1)),
      fun p => ((p.2.1,p.1.1),(p.2.2,p.1.2)), fun _ => rfl, fun _ => rfl⟩
  have h := e.sum_comp fun p => ‖Z p.1 p.2‖ ^ 2
  conv_lhs at h => rw [Fintype.sum_prod_type]
  conv_rhs at h => rw [Fintype.sum_prod_type]
  exact h

private theorem crossA_sqF (M : Matrix I (K × (J × L)) F) :
    matrixSqF (crossA M) = matrixSqF M := by
  simp only [matrixSqF, crossA, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private def contractCross (M : Matrix I (K × (J × L)) F) (x : I × J → F) :
    Matrix (K × J) (J × L) F :=
  Matrix.of fun z w => ∑ i, star (x (i, z.2)) * M i (z.1, w)

private theorem contractCross_sqF (M : Matrix I (K × (J × L)) F)
    (hop : ∀ x : I → F, (∑ j, ‖Mᴴ.mulVec x j‖ ^ 2) ≤ s ^ 2 * ∑ i, ‖x i‖ ^ 2)
    (x : I × J → F) :
    matrixSqF (contractCross M x) ≤ s ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  have he (k : K) (j : J) (w : J × L) :
      contractCross M x (k, j) w = star (Mᴴ.mulVec (fun i => x (i, j)) (k, w)) := by
    simp only [contractCross, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, star_sum, star_mul, star_star]
  unfold matrixSqF
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_comm (f := fun i j => ‖x (i, j)‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj := hop (fun i => x (i, j))
  rw [Fintype.sum_prod_type] at hj
  simpa only [he, norm_star] using hj

private def crossLeft (U : Matrix (K × J) (Fin q) F) : Matrix K (J × Fin q) F :=
  Matrix.of fun k p => U (k, p.1) p.2

private def crossRight (E : Matrix (J × L) (Fin q) F) : Matrix (J × Fin q) L F :=
  Matrix.of fun p l => E (p.1, l) p.2

private theorem crossLeft_sqF (U : Matrix (K × J) (Fin q) F) :
    matrixSqF (crossLeft U) = matrixSqF U := by
  simp only [matrixSqF, Fintype.sum_prod_type, crossLeft, Matrix.of_apply]

private theorem crossRight_sqF (E : Matrix (J × L) (Fin q) F) :
    matrixSqF (crossRight E) = matrixSqF E := by
  simp only [matrixSqF, Fintype.sum_prod_type, crossRight, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [Fintype K] in
private theorem cross_row_entry (M : Matrix I (K × (J × L)) F)
    (D : Matrix (I × J) (Fin p) F) (E : Matrix (J × L) (Fin q) F)
    (t : Fin p) (k : K) (l : L) :
    (Dᴴ * fromCrossB (E * (Eᴴ * (crossB M)ᵀ))) t (k, l) =
      (crossLeft (Eᴴ * (contractCross M (D.col t))ᵀ)ᵀ * crossRight E) k l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [fromCrossB, crossB, contractCross, crossLeft, crossRight, Matrix.of_apply,
    Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.col_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem cross_row_bound (M : Matrix I (K × (J × L)) F)
    (D : Matrix (I × J) (Fin p) F) (E : Matrix (J × L) (Fin q) F) (he : Eᴴ * E = 1)
    (hop : ∀ x : I → F, (∑ j, ‖Mᴴ.mulVec x j‖ ^ 2) ≤ s ^ 2 * ∑ i, ‖x i‖ ^ 2)
    (t : Fin p) :
    (∑ w, ‖(Dᴴ * fromCrossB (E * (Eᴴ * (crossB M)ᵀ))) t w‖ ^ 2) ≤
      s ^ 2 * (∑ i, ‖D i t‖ ^ 2) * q := by
  rw [Fintype.sum_prod_type]
  simp only [cross_row_entry]
  let R := contractCross M (D.col t)
  apply (matrixSqF_mul_le (crossLeft (Eᴴ * Rᵀ)ᵀ) (crossRight E)).trans
  rw [crossRight_sqF, crossLeft_sqF, cross_frame_size E he, matrixSqF_transpose]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (matrixSqF_adjoint_frame E he _).trans
  rw [matrixSqF_transpose]
  exact contractCross_sqF M hop (D.col t)

private theorem cross_projected_bound (M : Matrix I (K × (J × L)) F)
    (D : Matrix (I × J) (Fin p) F) (E : Matrix (J × L) (Fin q) F)
    (hd : Dᴴ * D = 1) (he : Eᴴ * E = 1)
    (hop : ∀ x : I → F, (∑ j, ‖Mᴴ.mulVec x j‖ ^ 2) ≤ s ^ 2 * ∑ i, ‖x i‖ ^ 2) :
    matrixSqF (Dᴴ * fromCrossB (E * (Eᴴ * (crossB M)ᵀ))) ≤ s ^ 2 * p * q := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun t _ => cross_row_bound M D E he hop t
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_comm (f := fun t i => ‖D i t‖ ^ 2)] at h
  rw [← cross_frame_size D hd]
  exact h

/-- Estimate the total norm from two crossing rank budgets. Regrouping
the right frame before estimating the two projections gives a square
root dependence on both ranks. -/
theorem cross_bound_sqrt (M : Matrix I (K × (J × L)) F)
    (hs : 0 ≤ s) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hop : ∀ x : I → F, (∑ j, ‖Mᴴ.mulVec x j‖ ^ 2) ≤ s ^ 2 * ∑ i, ‖x i‖ ^ 2)
    (ha : ∃ Y, Y.rank ≤ u ∧ matrixSqF (crossA M - Y) ≤ a ^ 2)
    (hb : ∃ Y, Y.rank ≤ v ∧ matrixSqF (crossB M - Y) ≤ b ^ 2) :
    Real.sqrt (matrixSqF M) ≤ a + b + Real.sqrt ((u : ℝ) * v) * s := by
  obtain ⟨p, D, hp, hd, hA⟩ := cross_project _ ha
  obtain ⟨Y, hy, herr⟩ := hb
  have hbt : ∃ Z, Z.rank ≤ v ∧ matrixSqF ((crossB M)ᵀ - Z) ≤ b ^ 2 := by
    refine ⟨Yᵀ, by rwa [Matrix.rank_transpose], ?_⟩
    rwa [← Matrix.transpose_sub, matrixSqF_transpose]
  obtain ⟨q, E, hq, he, hB⟩ := cross_project _ hbt
  let Z := E * (Eᴴ * (crossB M)ᵀ)
  let R := Dᴴ * fromCrossB Z
  have hdiff : matrixSqF (Dᴴ * crossA M - R) ≤ b ^ 2 := by
    unfold R
    rw [← Matrix.mul_sub]
    apply (matrixSqF_adjoint_frame D hd _).trans
    change matrixSqF (fromCrossB ((crossB M)ᵀ - Z)) ≤ _
    rwa [fromCrossB_sqF]
  have hR : Real.sqrt (matrixSqF R) ≤ Real.sqrt ((u : ℝ) * v) * s := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    apply (cross_projected_bound M D E hd he hop).trans
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm _ (s ^ 2), ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hp) (sq_nonneg _))
      (by exact_mod_cast hq) (by positivity) (by positivity)
  rw [← crossA_sqF M]
  apply (cross_triangle _ (D * (Dᴴ * crossA M))).trans
  rw [matrixSqF_frame D hd, add_assoc a b]
  refine add_le_add (Real.sqrt_le_iff.mpr ⟨ha0, hA⟩) ?_
  exact (cross_triangle _ R).trans (add_le_add (Real.sqrt_le_iff.mpr ⟨hb0, hdiff⟩) hR)

/-- The estimate used in the intersection lemma of the supplement. -/
theorem cross_bound (M : Matrix I (K × (J × L)) F)
    (hs : 0 ≤ s) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hop : ∀ x : I → F, (∑ j, ‖Mᴴ.mulVec x j‖ ^ 2) ≤ s ^ 2 * ∑ i, ‖x i‖ ^ 2)
    (ha : ∃ Y, Y.rank ≤ u ∧ matrixSqF (crossA M - Y) ≤ a ^ 2)
    (hb : ∃ Y, Y.rank ≤ v ∧ matrixSqF (crossB M - Y) ≤ b ^ 2) :
    Real.sqrt (matrixSqF M) ≤ a + b + Real.sqrt u * v * s := by
  apply (cross_bound_sqrt M hs ha0 hb0 hop ha hb).trans
  rw [Real.sqrt_mul (by positivity)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) hs)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  exact_mod_cast (show v ≤ v ^ 2 by nlinarith)

end SimApprox
end
end

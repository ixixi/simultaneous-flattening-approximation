module

public import SimApprox.Cut.Projection

/-! # Simultaneous projection on the individual axes

The local rank bound is enforced using the column space of each separate
singleton witness. The squared costs add with no dependence on the sizes
of the coordinates. -/

@[expose] public section
noncomputable section
namespace SimApprox

variable {K : Type} [RCLike K] {d : ℕ} {m : Fin d → ℕ}

theorem mapAxes_one (X : Arr K m) :
    mapAxes (m' := m) (fun _ => 1) X = X := by
  funext a
  simp only [mapAxes, Matrix.one_apply, Fintype.prod_ite_zero, Finset.prod_const_one,
    ← funext_iff, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem mapAxes_mul (A B : (i : Fin d) → Matrix (Fin (m i)) (Fin (m i)) K)
    (X : Arr K m) : mapAxes (fun i => A i * B i) X = mapAxes A (mapAxes B X) := by
  funext a
  simp only [mapAxes, Matrix.mul_apply, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.prod_mul_distrib, mul_assoc]

theorem blockMap_identity (A : (i : Fin d) → Matrix (Fin (m i)) (Fin (m i)) K)
    (S : Finset (Fin d)) (h : ∀ i ∈ S, A i = 1) : blockMap A S = 1 := by
  ext u v
  simp only [blockMap, Matrix.of_apply]
  have he (i : S) : A i.val (u i) (v i) = if u i = v i then 1 else 0 := by
    rw [h _ i.property, Matrix.one_apply]
  simp only [he, Fintype.prod_ite_zero, Finset.prod_const_one, ← funext_iff, Matrix.one_apply]

private def oneCoord (m : Fin d → ℕ) (i : Fin d) (a : Fin (m i)) : Coord m {i} :=
  fun j => Fin.cast (congrArg m (Finset.mem_singleton.mp j.property).symm) a

private theorem oneCoord_eta (i : Fin d) (u : Coord m {i}) :
    oneCoord m i (u ⟨i,Finset.mem_singleton_self _⟩) = u := by
  funext j
  obtain ⟨j,h⟩ := j
  obtain rfl := Finset.mem_singleton.mp h
  rfl

/-- Realize an arbitrary operator on a singleton cut as an axis map. -/
theorem local_axis_map (i : Fin d) (P : Matrix (Coord m {i}) (Coord m {i}) K) :
    ∃ A : (j : Fin d) → Matrix (Fin (m j)) (Fin (m j)) K, (A i).rank ≤ P.rank ∧
      ∀ Y : Arr K m, flat {i} (mapAxes A Y) = P * flat {i} Y := by
  let A : (j : Fin d) → Matrix (Fin (m j)) (Fin (m j)) K :=
    Function.update (fun _ => 1) i (P.submatrix (oneCoord m i) (oneCoord m i))
  have ha : A i = P.submatrix (oneCoord m i) (oneCoord m i) := Function.update_self ..
  have hb : blockMap A {i} = P := by
    ext u v
    simp only [blockMap, Matrix.of_apply]
    rw [Finset.prod_eq_single_of_mem (⟨i,Finset.mem_singleton_self _⟩ :
      ({i} : Finset (Fin d))) (Finset.mem_univ _) (by
        intro b _ h
        exact (h (Subtype.ext (Finset.mem_singleton.mp b.property))).elim)]
    simp only [ha, Matrix.submatrix_apply, oneCoord_eta]
  have hc : blockMap A {i}ᶜ = 1 := blockMap_identity _ _ fun j hj =>
    Function.update_of_ne (fun h => Finset.mem_compl.mp hj (Finset.mem_singleton.mpr h)) _ _
  refine ⟨A,ha ▸ ?_,fun Y => ?_⟩
  · exact P.rank_submatrix_le _ _
  rw [flat_mapAxes, hb, hc, Matrix.transpose_one, Matrix.mul_one]

theorem matrixSqF_eq_zero {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J K) :
    matrixSqF M = 0 ↔ M = 0 := by
  simp only [matrixSqF, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), Finset.mem_univ,
    forall_const, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h => Matrix.ext h, fun h i j => by simp [h]⟩

private theorem projection_contractive {I J : Type} [Fintype I] [Fintype J]
    {Z : Matrix I J K} {P : Matrix I I K} (hP : ∀ X Y : Matrix I J K,
      matrixSqF (X - P * Y) ≤ matrixSqF (X - Z) + matrixSqF (X - Y))
    (V : Matrix I J K) : matrixSqF (P * V) ≤ matrixSqF V := by
  have he := hP Z Z
  have hzero : matrixSqF (0 : Matrix I J K) = 0 := (matrixSqF_eq_zero _).mpr rfl
  rw [sub_self, hzero, add_zero] at he
  have hz := sub_eq_zero.mp ((matrixSqF_eq_zero _).mp
    (le_antisymm he (matrixSqF_nonneg _)))
  simpa only [Matrix.mul_sub, ← hz, sub_self, hzero, zero_add, sub_sub_cancel] using hP Z (Z - V)

/-- Only singleton witnesses are used. A single product of local maps
then has squared error at most the sum of their budgets. -/
theorem project_axes_contractive {X : Arr K m} {n : ℕ} (η : Fin d → ℝ)
    (h : ∀ i : Fin d, ∃ Z : Arr K m, (flat {i} Z).rank ≤ n ∧ sqF (X - Z) ≤ η i)
    (S : Finset (Fin d)) :
    ∃ A : (i : Fin d) → Matrix (Fin (m i)) (Fin (m i)) K,
      (∀ i ∈ S, (A i).rank ≤ n) ∧ sqF (X - mapAxes A X) ≤ ∑ i ∈ S, η i ∧
      ∀ U V : Arr K m, sqF (mapAxes A U - mapAxes A V) ≤ sqF (U - V) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, by simp, ?_⟩
    simp [mapAxes_one, sqF]
  | @insert i S hi ih =>
    obtain ⟨A,ha,he,hd⟩ := ih
    obtain ⟨Z,hZ,hη⟩ := h i
    obtain ⟨P,hP,hb⟩ := exists_column_projection (flat {i} Z)
    obtain ⟨B,hB,hflat⟩ := local_axis_map i P
    refine ⟨fun j => B j * A j, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (Matrix.rank_mul_le_left _ _).trans (hB.trans (hP.trans hZ))
      · exact (Matrix.rank_mul_le_right _ _).trans (ha j hj)
    · rw [mapAxes_mul, Finset.sum_insert hi]
      refine le_trans ?_ (add_le_add hη he)
      rw [sqF_sub_eq_sum_flat {i}, hflat, sqF_sub_eq_sum_flat {i} X Z,
        sqF_sub_eq_sum_flat {i} X (mapAxes A X)]
      exact hb _ _
    intro U V
    refine le_trans ?_ (hd U V)
    rw [mapAxes_mul, mapAxes_mul, sqF_sub_eq_sum_flat {i}, hflat, hflat,
      sqF_sub_eq_sum_flat {i} (mapAxes A U) (mapAxes A V)]
    have hc := projection_contractive hb (flat {i} (mapAxes A U) - flat {i} (mapAxes A V))
    rw [Matrix.mul_sub] at hc
    exact hc

/-- Only singleton witnesses are used. A single product of local maps
then has squared error at most the sum of their budgets. -/
theorem project_axes {X : Arr K m} {n : ℕ} (η : Fin d → ℝ)
    (h : ∀ i : Fin d, ∃ Z : Arr K m, (flat {i} Z).rank ≤ n ∧ sqF (X - Z) ≤ η i)
    (S : Finset (Fin d)) :
    ∃ A : (i : Fin d) → Matrix (Fin (m i)) (Fin (m i)) K,
      (∀ i ∈ S, (A i).rank ≤ n) ∧ sqF (X - mapAxes A X) ≤ ∑ i ∈ S, η i := by
  obtain ⟨A,ha,he,_⟩ := project_axes_contractive η h S
  exact ⟨A,ha,he⟩

theorem rank_singleton_blockMap (A : (i : Fin d) → Matrix (Fin (m i)) (Fin (m i)) K)
    (i : Fin d) : (blockMap A {i}).rank ≤ (A i).rank := by
  let e := fun u : Coord m {i} => u ⟨i,Finset.mem_singleton_self _⟩
  have he : blockMap A {i} = (A i).submatrix e e := by
    ext u v
    simp only [blockMap, Matrix.of_apply]
    rw [Finset.prod_eq_single_of_mem (⟨i,Finset.mem_singleton_self _⟩ :
      ({i} : Finset (Fin d))) (Finset.mem_univ _) (by
        intro b _ h
        exact (h (Subtype.ext (Finset.mem_singleton.mp b.property))).elim)]
    rfl
  rw [he]
  exact (A i).rank_submatrix_le _ _

/-- The projected input has small singleton ranks and retains every
cutwise comparison. It stays in the original coordinate spaces. -/
theorem project_cutwise {X : Arr K m} {n : ℕ} {η : ℝ} (h : Cutwise n X η) :
    ∃ Y : Arr K m, (∀ i : Fin d, (flat {i} Y).rank ≤ n) ∧
      sqF (X - Y) ≤ (d : ℝ) * η ∧ Cutwise n Y η := by
  obtain ⟨A,ha,he,hd⟩ := project_axes_contractive (X := X) (n := n)
    (fun _ => η) (fun i => h {i}) Finset.univ
  refine ⟨mapAxes A X,?_,by simpa using he,?_⟩
  · intro i
    rw [flat_mapAxes]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans
      ((rank_singleton_blockMap A i).trans (ha i (Finset.mem_univ _))))
  intro S
  obtain ⟨Z,hZ,herr⟩ := h S
  exact ⟨mapAxes A Z,(rank_flat_mapAxes A S Z).trans hZ,(hd X Z).trans herr⟩

end SimApprox
end
end

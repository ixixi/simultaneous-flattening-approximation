module

public import SimApprox.Cut.Reindex

/-! # Linear maps on individual tensor factors

The local dimensions may change independently. The formula is bilinear in
row and column coefficients, so the right factor uses ordinary transpose.
-/

@[expose] public section
noncomputable section
namespace SimApprox

variable {d : ℕ} {m m' : Fin d → ℕ} {𝕂 : Type} [CommSemiring 𝕂]
  (A : (i : Fin d) → Matrix (Fin (m' i)) (Fin (m i)) 𝕂)

/-- Apply the given matrices on all axes at once. -/
def mapAxes (X : Arr 𝕂 m) : Arr 𝕂 m' :=
  fun a => ∑ b : FullIdx m, (∏ i, A i (a i) (b i)) * X b

/-- The matrix of the same operation restricted to a set of axes. -/
def blockMap (S : Finset (Fin d)) : Matrix (Coord m' S) (Coord m S) 𝕂 :=
  Matrix.of fun u v => ∏ i : {j : Fin d // j ∈ S}, A i.val (u i) (v i)

theorem blockMap_split (S : Finset (Fin d)) (a : FullIdx m') (b : FullIdx m) :
    blockMap A S (split_equiv m' S a).1 (split_equiv m S b).1 *
      blockMap A Sᶜ (split_equiv m' S a).2 (split_equiv m S b).2 =
    ∏ i, A i (a i) (b i) := by
  let f := fun i => A i (a i) (b i)
  exact (congrArg₂ (· * ·) (S.prod_coe_sort f) (Sᶜ.prod_coe_sort f)).trans
    (S.prod_mul_prod_compl f)

/-- In every flattening the axis maps act by a left and a right matrix. -/
theorem flat_mapAxes (S : Finset (Fin d)) (X : Arr 𝕂 m) :
    flat S (mapAxes A X) = blockMap A S * flat S X * (blockMap A Sᶜ).transpose := by
  apply Matrix.ext
  intro u v
  obtain ⟨a, ha⟩ := (split_equiv m' S).surjective (u, v)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
  refine (flat_apply_split S (mapAxes A X) a).trans ?_
  rw [mapAxes, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  rw [← (split_equiv m S).sum_comp]
  apply Finset.sum_congr rfl
  intro b _
  rw [flat_apply_split, ← blockMap_split A S, mul_right_comm]
  rfl

theorem rank_flat_mapAxes {F : Type} [Field F]
    (L : (i : Fin d) → Matrix (Fin (m' i)) (Fin (m i)) F)
    (S : Finset (Fin d)) (X : Arr F m) :
    (flat S (mapAxes L X)).rank ≤ (flat S X).rank := by
  rw [flat_mapAxes]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem AllCuts.mapAxes {F : Type} [Field F] {n : ℕ} {X : Arr F m}
    (h : AllCuts n X) (L : (i : Fin d) → Matrix (Fin (m' i)) (Fin (m i)) F) :
    AllCuts n (SimApprox.mapAxes L X) :=
  fun S => (rank_flat_mapAxes L S X).trans (h S)

end SimApprox
end
end

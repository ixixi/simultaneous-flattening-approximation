module

public import SimApprox.Basic

/-! # Coordinates of a cut

Flattening is a bijective reshaping, including at the two trivial cuts.
The last lemma identifies the matrix witnesses in the manuscript with
the array witnesses used in the Lean statement.
-/

@[expose] public section
noncomputable section
namespace SimApprox

variable {d : ℕ} {𝕂 : Type}

/-- Split an index into its row and column coordinates. The inverse uses
exactly the branch in the definition of `flat`. -/
def split_equiv (m : Fin d → ℕ) (S : Finset (Fin d)) :
    FullIdx m ≃ Coord m S × Coord m Sᶜ where
  toFun a := (fun i => a i.val, fun i => a i.val)
  invFun p i := if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_compl.mpr h⟩
  left_inv a := by
    funext i
    dsimp only
    split <;> rfl
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext i
      exact dite_eq_left i.property
    · funext i
      exact dite_eq_right (Finset.mem_compl.mp i.property)

/-- Split a block into disjoint subblocks, including empty blocks. -/
def splitUnion (m : Fin d → ℕ) {S T : Finset (Fin d)} (h : Disjoint S T) :
    Coord m (S ∪ T) ≃ Coord m S × Coord m T where
  toFun a := (fun i => a ⟨i.val, Finset.mem_union.mpr (.inl i.property)⟩,
    fun i => a ⟨i.val, Finset.mem_union.mpr (.inr i.property)⟩)
  invFun p i := if hi : i.val ∈ S then p.1 ⟨i.val, hi⟩
    else p.2 ⟨i.val, (Finset.mem_union.mp i.property).resolve_left hi⟩
  left_inv a := by
    funext i
    dsimp only
    split <;> rfl
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext i
      exact dite_eq_left i.property
    · funext i
      exact dite_eq_right (Finset.disjoint_left.mp h.symm i.property)

variable {m : Fin d → ℕ}

/-- Restricting in two steps gives the same three indices as direct restriction. -/
theorem splitUnion_split {S T : Finset (Fin d)} (h : Disjoint S T) (a : FullIdx m) :
    let p := split_equiv m (S ∪ T) a
    (splitUnion m h p.1, p.2) =
      (((split_equiv m S a).1, (split_equiv m T a).1), (split_equiv m (S ∪ T) a).2) :=
  rfl

theorem flat_apply_split (S : Finset (Fin d)) (X : Arr 𝕂 m) (a : FullIdx m) :
    flat S X ((split_equiv m S) a).1 ((split_equiv m S) a).2 = X a :=
  congrArg X ((split_equiv m S).symm_apply_apply a)

/-- Every matrix of this shape comes from a unique array over the same field. -/
def flatEquiv (𝕂 : Type) (m : Fin d → ℕ) (S : Finset (Fin d)) :
    Arr 𝕂 m ≃ Matrix (Coord m S) (Coord m Sᶜ) 𝕂 where
  toFun := flat S
  invFun A a := A ((split_equiv m S) a).1 ((split_equiv m S) a).2
  left_inv X := funext (flat_apply_split S X)
  right_inv A := Matrix.ext fun u v =>
    congrArg (fun p : Coord m S × Coord m Sᶜ => A p.1 p.2)
      ((split_equiv m S).apply_symm_apply (u, v))

/-- Relabel coordinates along an equality of axis sets without changing any entry. -/
def coordCongr (m : Fin d → ℕ) {S T : Finset (Fin d)} (h : S = T) :
    Coord m S ≃ Coord m T where
  toFun u i := u ⟨i.val, h.symm ▸ i.property⟩
  invFun v i := v ⟨i.val, h ▸ i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Complementation transposes the matrix, with no conjugation even over ℂ. -/
theorem flat_compl (S : Finset (Fin d)) (X : Arr 𝕂 m) :
    flat Sᶜ X = (flat S X).transpose.submatrix (Equiv.refl _) (coordCongr m (compl_compl S)) := by
  apply Matrix.ext
  intro u v
  simp only [flat, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply, Equiv.refl_apply]
  apply congrArg X
  funext i
  by_cases h : i ∈ S
  · rw [dite_eq_left h, dite_eq_right (show i ∉ Sᶜ by simp [h])]
    rfl
  · rw [dite_eq_right h, dite_eq_left (Finset.mem_compl.mpr h)]

theorem rank_flat_compl [Field 𝕂] (S : Finset (Fin d)) (X : Arr 𝕂 m) :
    (flat Sᶜ X).rank = (flat S X).rank := by
  rw [flat_compl, Matrix.rank_submatrix, Matrix.rank_transpose]

theorem card_coord_empty (m : Fin d → ℕ) : Fintype.card (Coord m ∅) = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  exact ⟨fun i => (Finset.notMem_empty _ i.property).elim,
    fun _ => funext fun i => (Finset.notMem_empty _ i.property).elim⟩

theorem rank_flat_empty [Field 𝕂] (X : Arr 𝕂 m) : (flat ∅ X).rank ≤ 1 :=
  (flat ∅ X).rank_le_card_height.trans_eq (card_coord_empty m)

theorem rank_flat_univ [Field 𝕂] (X : Arr 𝕂 m) : (flat Finset.univ X).rank ≤ 1 := by
  rw [← Finset.compl_empty]
  exact (rank_flat_compl ∅ X).trans_le (rank_flat_empty X)

/-- The coordinate pairing is unchanged by the same reshaping of both arrays. -/
theorem sum_star_mul_flat [AddCommMonoid 𝕂] [Mul 𝕂] [Star 𝕂]
    (S : Finset (Fin d)) (X Y : Arr 𝕂 m) :
    (∑ a, star (X a) * Y a) = ∑ u, ∑ v, star (flat S X u v) * flat S Y u v := by
  rw [← (split_equiv m S).symm.sum_comp (fun a => star (X a) * Y a), Fintype.sum_prod_type]
  rfl

theorem sqF_eq_sum_flat [NormedField 𝕂] (S : Finset (Fin d)) (X : Arr 𝕂 m) :
    sqF X = ∑ u, ∑ v, ‖flat S X u v‖ ^ 2 := by
  rw [sqF, ← (split_equiv m S).symm.sum_comp (fun a => ‖X a‖ ^ 2), Fintype.sum_prod_type]
  rfl

theorem sqF_sub_eq_sum_flat [NormedField 𝕂] (S : Finset (Fin d)) (X Z : Arr 𝕂 m) :
    sqF (X - Z) = ∑ u, ∑ v, ‖flat S X u v - flat S Z u v‖ ^ 2 :=
  sqF_eq_sum_flat S (X - Z)

/-- The input of (2) can equivalently quantify over one matrix per cut. -/
theorem cutwise_iff_matrix [NormedField 𝕂] (n : ℕ) (X : Arr 𝕂 m) (η : ℝ) :
    Cutwise n X η ↔ ∀ S : Finset (Fin d), ∃ A : Matrix (Coord m S) (Coord m Sᶜ) 𝕂,
      A.rank ≤ n ∧ (∑ u, ∑ v, ‖flat S X u v - A u v‖ ^ 2) ≤ η := by
  constructor
  · intro h S
    obtain ⟨Z, hr, he⟩ := h S
    exact ⟨flat S Z, hr, (sqF_sub_eq_sum_flat S X Z).symm.trans_le he⟩
  · intro h S
    obtain ⟨A, hr, he⟩ := h S
    let Z := (flatEquiv 𝕂 m S).symm A
    have hZ : flat S Z = A := (flatEquiv 𝕂 m S).apply_symm_apply A
    refine ⟨Z, ?_, ?_⟩
    · rwa [hZ]
    · rwa [sqF_sub_eq_sum_flat S, hZ]

end SimApprox
end
end

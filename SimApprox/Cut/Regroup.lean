module

public import SimApprox.Cut.MoveBlock

/-! # Regrouping the row indices of a flattening -/

@[expose] public section
noncomputable section
namespace SimApprox

variable {q : ℕ} {b : Fin q → ℕ} {J K : Type}

/-- Retain the row factors in T and place all remaining factors after J. -/
def rowCut (T : Finset (Fin q)) (M : Matrix (FullIdx b) J K) :
    Matrix (Coord b T) (J × Coord b Tᶜ) K :=
  Matrix.of fun u p => flat T (M.col p.1) u p.2

variable {d : ℕ} {m : Fin d → ℕ} {S : Finset (Fin d)}

/-- Choose one encoding for the entire partition. To read an axis we
only need the encoded coordinate of its own block. -/
private theorem regroup_equiv (m : Fin d → ℕ) (S : Finset (Fin d))
    (B : Fin q → Finset (Fin d)) (hB : Finset.univ.biUnion B = S)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    ∃ (a : S → Fin q) (b : Fin q → ℕ) (e : FullIdx b ≃ Coord m S),
      (∀ j, ∀ i : S, i.val ∈ B j ↔ a i = j) ∧
      ∀ i : S, ∀ x y, x (a i) = y (a i) → e x i = e y i := by
  have hsub (j) : B j ⊆ S := by
    rw [← hB]
    exact Finset.subset_biUnion_of_mem B (Finset.mem_univ j)
  have hown (i : S) : ∃ j, i.val ∈ B j := by
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp (show i.val ∈ Finset.univ.biUnion B by
      rw [hB]; exact i.property)
    exact ⟨j,hj⟩
  choose a ha using hown
  have hu (j : Fin q) (i : S) : i.val ∈ B j ↔ a i = j := by
    constructor
    · intro hi
      by_contra hn
      exact Finset.disjoint_left.mp (hd _ _ hn) (ha i) hi
    · rintro rfl
      exact ha i
  let b := fun j => Fintype.card (Coord m (B j))
  let decode := fun j => (Fintype.equivFin (Coord m (B j))).symm
  let f : FullIdx b → Coord m S := fun x i => decode (a i) (x (a i)) ⟨i.val,ha i⟩
  let g : Coord m S → FullIdx b := fun y j =>
    (decode j).symm (fun i => y ⟨i.val, hsub j i.property⟩)
  have hread (x : FullIdx b) (i : S) (j) (h : i.val ∈ B j) :
      f x i = decode j (x j) ⟨i.val,h⟩ := by
    obtain rfl := (hu j i).mp h
    rfl
  have hfg : Function.LeftInverse g f := by
    intro x
    funext j
    apply (decode j).injective
    dsimp only [g]
    rw [Equiv.apply_symm_apply]
    funext i
    exact hread x _ j i.property
  have hgf : Function.RightInverse g f := by
    intro y
    funext i
    dsimp only [f, g]
    rw [Equiv.apply_symm_apply]
  refine ⟨a,b,⟨f,g,hfg,hgf⟩,hu,?_⟩
  intro i x y he
  change f x i = f y i
  dsimp only [f]
  rw [he]

/-- A rectangular reshaping whose row and column coordinates depend on
the corresponding labels separately cannot increase matrix rank. -/
private theorem rank_separated [Field K] {R C : Type} [Fintype R] [Fintype C]
    (X : Arr K m) (U : Finset (Fin d)) (p : R → C → FullIdx m)
    (hr : ∀ r c c' i, i ∈ U → p r c i = p r c' i)
    (hc : ∀ r r' c i, i ∉ U → p r c i = p r' c i) :
    (Matrix.of fun r c => X (p r c)).rank ≤ (flat U X).rank := by
  rcases isEmpty_or_nonempty R with h | hR
  · apply (Matrix.rank_le_card_height _).trans
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _
  rcases isEmpty_or_nonempty C with h | hC
  · apply (Matrix.rank_le_card_width _).trans
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _
  obtain ⟨r₀⟩ := hR
  obtain ⟨c₀⟩ := hC
  let row : R → Coord m U := fun r i => p r c₀ i.val
  let col : C → Coord m Uᶜ := fun c i => p r₀ c i.val
  have he : (Matrix.of fun r c => X (p r c)) = (flat U X).submatrix row col := by
    ext r c
    simp only [Matrix.of_apply, Matrix.submatrix_apply, flat]
    apply congrArg X
    funext i
    by_cases h : i ∈ U
    · rw [dite_eq_left h]
      exact hr r c c₀ i h
    · rw [dite_eq_right h]
      exact hc r r₀ c i h
  rw [he]
  exact Matrix.rank_submatrix_le _ _ _

/-- Split the encoded factors into two groups, with the original outside
index carried along on the column side. -/
private theorem rank_regroup [Field K] {R C : Type} [Fintype R] [Fintype C]
    (a : S → Fin q) (e : FullIdx b ≃ Coord m S)
    (he : ∀ i : S, ∀ x y : FullIdx b, x (a i) = y (a i) → e x i = e y i)
    (U : Finset (Fin d)) (T : Finset (Fin q)) (hU : U ⊆ S)
    (hu : ∀ i : S, i.val ∈ U ↔ a i ∈ T)
    (X : Arr K m) (p : R → C → FullIdx b)
    (hr : ∀ r c c' i, i ∈ T → p r c i = p r c' i)
    (hc : ∀ r r' c i, i ∉ T → p r c i = p r' c i) :
    (Matrix.of fun (r : R) (v : Coord m Sᶜ × C) =>
      flat S X (e (p r v.2)) v.1).rank ≤ (flat U X).rank := by
  apply rank_separated X U (fun r (v : Coord m Sᶜ × C) =>
    (split_equiv m S).symm (e (p r v.2), v.1))
  · intro r v w i hi
    dsimp only [split_equiv,Equiv.coe_fn_symm_mk]
    rw [dite_eq_left (hU hi), dite_eq_left (hU hi)]
    exact he _ _ _ (hr r v.2 w.2 _ ((hu _).mp hi))
  · intro r t v i hi
    dsimp only [split_equiv,Equiv.coe_fn_symm_mk]
    by_cases h : i ∈ S
    · rw [dite_eq_left h, dite_eq_left h]
      exact he _ _ _ (hc r t v.2 _ (mt (hu _).mpr hi))
    rw [dite_eq_right h, dite_eq_right h]

/-- Group a partition of S into row factors. The same encoding applies
to the input and to every cut witness. A singleton row factor corresponds
to its block, and moving it to the columns leaves the relative complement. -/
theorem regroup_cuts (K : Type) [RCLike K] {d q : ℕ} (m : Fin d → ℕ) (S : Finset (Fin d))
    (B : Fin q → Finset (Fin d)) (hB : Finset.univ.biUnion B = S)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    ∃ (b : Fin q → ℕ) (e : FullIdx b ≃ Coord m S), ∀ (X : Arr K m) (i : Fin q),
      (rowCut {i} ((flat S X).submatrix e (Equiv.refl _))).rank ≤ (flat (B i) X).rank ∧
      (moveBlock {i} ((flat S X).submatrix e (Equiv.refl _))).rank ≤ (flat (S \ B i) X).rank := by
  obtain ⟨a,b,e,ha,he⟩ := regroup_equiv m S B hB hd
  refine ⟨b,e,?_⟩
  intro X i
  have hsub : B i ⊆ S := by
    rw [← hB]
    exact Finset.subset_biUnion_of_mem B (Finset.mem_univ i)
  have hu (j : S) : j.val ∈ B i ↔ a j ∈ ({i} : Finset (Fin q)) :=
    (ha i j).trans Finset.mem_singleton.symm
  constructor
  · apply rank_regroup a e he (B i) {i} hsub hu X (fun (r : Coord b {i}) (c : Coord b {i}ᶜ) =>
      (split_equiv b {i}).symm (r,c))
    · intro r c c' j hj
      dsimp only [split_equiv,Equiv.coe_fn_symm_mk]
      rw [dite_eq_left hj, dite_eq_left hj]
    · intro r r' c j hj
      dsimp only [split_equiv,Equiv.coe_fn_symm_mk]
      rw [dite_eq_right hj, dite_eq_right hj]
  · have hv (j : S) : j.val ∈ S \ B i ↔ a j ∈ ({i} : Finset (Fin q))ᶜ := by
      rw [Finset.mem_sdiff, Finset.mem_compl, hu, and_iff_right j.property]
    apply rank_regroup a e he (S \ B i) {i}ᶜ Finset.sdiff_subset hv X
      (fun (r : Coord b {i}ᶜ) (c : Coord b {i}) => (split_equiv b {i}).symm (c,r))
    · intro r c c' j hj
      dsimp only [split_equiv,Equiv.coe_fn_symm_mk]
      rw [dite_eq_right (Finset.mem_compl.mp hj), dite_eq_right (Finset.mem_compl.mp hj)]
    · intro r r' c j hj
      have hj' : j ∈ ({i} : Finset (Fin q)) := by simpa using hj
      dsimp only [split_equiv,Equiv.coe_fn_symm_mk]
      rw [dite_eq_left hj', dite_eq_left hj']

end SimApprox
end
end

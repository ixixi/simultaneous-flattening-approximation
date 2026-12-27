module

public import SimApprox.Extract.SliceAxes

/-! # Passing from the reference cut to the row axes

Enumerate the axes outside the reference set P. Moving one such
axis into the column index gives a submatrix of the transposed
flattening for P with that axis adjoined. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {d q n r : ℕ} {F J : Type} [RCLike F] {γ η : ℝ}

/-- A separate rank-r witness after moving any one row axis to the columns. -/
def MoveBudget {b : Fin q → ℕ} [Fintype J] (M : Matrix (FullIdx b) J F)
    (r : ℕ) (η : ℝ) : Prop :=
  ∀ i : Fin q, ∃ V : Matrix (FullIdx b) J F,
    (moveBlock {i} V).rank ≤ r ∧ matrixSqF (M - V) ≤ η

theorem MoveBudget.change {b : Fin q → ℕ} [Fintype J] {M : Matrix (FullIdx b) J F}
    (h : MoveBudget M r η) (D : ∀ i, Matrix (Fin (b i)) (Fin (b i)) F)
    (hd : ∀ i, (D i)ᴴ * D i = 1) : MoveBudget (rowMap D * M) r η := by
  intro i
  obtain ⟨V, hv, he⟩ := h i
  exact ⟨rowMap D * V, (rank_moveBlock_rowMap D {i} V).trans hv, by
    rwa [← Matrix.mul_sub, matrixSqF_frame _ (rowMap_frame D hd)]⟩

variable {P : Finset (Fin d)}

/-- Row coordinates on the complement of P in the chosen enumeration. -/
def complementCoordinates (n : ℕ) (e : Fin q ≃ ↥Pᶜ) :
    FullIdx (fun _ : Fin q => n) ≃ Coord (fun _ => n) Pᶜ :=
  Equiv.arrowCongr e (Equiv.refl (Fin n))

/-- The transposed reference matrix with its tensor row index enumerated. -/
def referenceRows (e : Fin q ≃ ↥Pᶜ) (X : Arr F (fun _ : Fin d => n)) :
    Matrix (FullIdx (fun _ : Fin q => n)) (Coord (fun _ => n) P) F :=
  (flat P X)ᵀ.submatrix (complementCoordinates n e) (Equiv.refl _)

theorem rank_move_referenceRows (a₀ : Fin n) (e : Fin q ≃ ↥Pᶜ)
    (X : Arr F (fun _ : Fin d => n)) (i : Fin q) :
    (moveBlock {i} (referenceRows e X)).rank ≤ (flat (insert (e i).val P) X).rank := by
  let m := fun _ : Fin d => n
  let b := fun _ : Fin q => n
  let S := insert (e i).val P
  let p (x : Coord b {i}ᶜ) (y : Coord m P × Coord b {i}) :=
    (split_equiv m P).symm (y.1,
      complementCoordinates n e ((split_equiv b {i}).symm (y.2, x)))
  let x₀ : Coord b {i}ᶜ := fun _ => a₀
  let y₀ : Coord m P × Coord b {i} := (fun _ => a₀, fun _ => a₀)
  let u := fun x => (split_equiv m S (p x y₀)).2
  let v := fun y => (split_equiv m S (p x₀ y)).1
  have hp (x y) (j : Fin d) (hj : j ∈ P) : p x y j = y.1 ⟨j, hj⟩ :=
    dite_eq_left hj
  have hq (x y) (j : Fin q) :
      p x y (e j).val = (split_equiv b {i}).symm (y.2, x) j := by
    dsimp only [p, split_equiv, Equiv.coe_fn_symm_mk]
    rw [dite_eq_right (Finset.mem_compl.mp (e j).property)]
    change (split_equiv b {i}).symm (y.2, x) (e.symm (e j)) = _
    rw [e.symm_apply_apply]
    rfl
  have he : moveBlock {i} (referenceRows e X) = (flat S X)ᵀ.submatrix u v := by
    ext x y
    change X (p x y) = flat S X (v y) (u x)
    have hu : (split_equiv m S (p x y)).2 = u x := by
      funext t
      obtain ⟨j, hj⟩ := t
      have hj' := Finset.mem_compl.mp hj
      rw [show S = insert (e i).val P by rfl, Finset.mem_insert, not_or] at hj'
      obtain ⟨k, hk⟩ := e.surjective ⟨j, Finset.mem_compl.mpr hj'.2⟩
      have hki : k ≠ i := fun h =>
        hj'.1 ((congrArg Subtype.val hk).symm.trans (congrArg (fun z => (e z).val) h))
      change p x y j = p x y₀ j
      rw [← show (e k).val = j from congrArg Subtype.val hk, hq, hq]
      dsimp only [split_equiv, Equiv.coe_fn_symm_mk]
      rw [dite_eq_right (mt Finset.mem_singleton.mp hki),
          dite_eq_right (mt Finset.mem_singleton.mp hki)]
    have hv : (split_equiv m S (p x y)).1 = v y := by
      funext t
      obtain ⟨j, hj⟩ := t
      change p x y j = p x₀ y j
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hq, hq]
        dsimp only [split_equiv, Equiv.coe_fn_symm_mk]
        rw [dite_eq_left (Finset.mem_singleton_self i),
            dite_eq_left (Finset.mem_singleton_self i)]
      · rw [hp _ _ _ hj, hp _ _ _ hj]
    rw [← hu, ← hv, flat_apply_split]
  rw [he]
  exact (Matrix.rank_submatrix_le _ _ _).trans_eq (Matrix.rank_transpose _)

theorem referenceRows_budget (a₀ : Fin n) (e : Fin q ≃ ↥Pᶜ)
    {X : Arr F (fun _ : Fin d => n)} (h : Cutwise r X η) :
    MoveBudget (referenceRows e X) r η := by
  intro i
  obtain ⟨Z, hz, he⟩ := h (insert (e i).val P)
  refine ⟨referenceRows e Z, (rank_move_referenceRows a₀ e Z i).trans hz, ?_⟩
  have hsq := matrixSqF_reindex (complementCoordinates n e) (Equiv.refl _)
    (flat P X - flat P Z)ᵀ
  rw [matrixSqF_transpose] at hsq
  exact hsq.trans_le ((sqF_sub_eq_sum_flat P X Z).symm.trans_le he)

/-- Carry all the reference-cut bounds, and the budgets of the
enlarged cuts, into the same row coordinates. -/
theorem ReferenceCut.rows {X : Arr F (fun _ : Fin d => n)}
    (h : ReferenceCut r X γ) (hX : Cutwise r X η) (a₀ : Fin n) :
    ∃ (P : Finset (Fin d)) (e : Fin Pᶜ.card ≃ ↥Pᶜ)
      (L : Matrix (Coord (fun _ => n) P) (Fin r) F)
      (U : Matrix (FullIdx (fun _ : Fin Pᶜ.card => n)) (Fin r) F),
      P.card ≤ r - 1 ∧ referenceRows e X = U * Lᵀ ∧ Lᴴ * L = 1 ∧ matrixSqF U ≤ 4 ∧
      SliceLower U γ ∧ MoveBudget (U * Lᵀ) r η := by
  obtain ⟨P, L, U, hp, hZ, hL, hU, hmin⟩ := h
  let e := Pᶜ.equivFin.symm
  let V := U.submatrix (complementCoordinates n e) (Equiv.refl _)
  have he : referenceRows e X = V * Lᵀ := by
    unfold referenceRows
    rw [hZ]
    rfl
  refine ⟨P, e, L, V, hp, he, hL, (matrixSqF_reindex _ _ _).trans_le hU, ?_, ?_⟩
  · intro v hv
    exact (hmin v hv).trans_eq ((complementCoordinates n e).sum_comp
      (fun i => ‖U.mulVec v i‖ ^ 2)).symm
  rw [← he]
  exact referenceRows_budget a₀ e hX

end SimApprox
end
end

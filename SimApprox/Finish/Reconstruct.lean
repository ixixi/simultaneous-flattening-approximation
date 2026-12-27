module

public import SimApprox.Finish.Exact

/-! # The final rank and norm estimates on the same tensor -/

@[expose] public section
noncomputable section
namespace SimApprox
open Products Matrix Filter

variable {κ H : Type} [Fintype κ] [Fintype H] [DecidableEq H]
  {ρ : ℕ → ℝ} {n r : ℕ} {d : ℕ → ℕ}
  {E P : (j : ℕ) → Finset (Fin (d j))} {real : Prop} {π : Equiv.Perm H}

theorem reconstruct (hρ : IsScale ρ) (hd : ∀ j, Disjoint (P j) (E j))
    (C : (j : ℕ) → Matrix (Coord (fun _ => n) (E j)) (Fin r) ℂ)
    (L : (j : ℕ) → Matrix (Coord (fun _ => n) (P j)) (Fin r) ℂ)
    (A : (j : ℕ) → Coord (fun _ => n) (P j ∪ E j)ᶜ → Mat r)
    (G G' : ℕ → Mat r)
    (y : (j : ℕ) → CutTuple κ H n r (E j) (P j)) (hy : ∀ j, (y j).Valid real π)
    (B : (j : ℕ) → ↥((P j ∪ E j)ᶜ) → Fin n → Algebra.adjoin ℂ (Set.range (y j).T))
    (hc : Moderate ρ (fun j => frob (C j))) (hl : Moderate ρ (fun j => frob (L j)))
    (ha : Moderate ρ (fun j => arrayNorm (A j)))
    (hg : StableUnit ρ G G') (hmem : ∀ j, G' j ∈ Algebra.adjoin ℂ (Set.range (y j).T))
    (hr : ∀ j, ∀ S ⊆ P j ∪ E j, (coreMatrix (y j).T (y j).C (y j).L S).rank ≤ r)
    (he : Small ρ (fun j => frob (C j * G j - (y j).C)))
    (hf : Small ρ (fun j => frob (L j - (y j).L)))
    (hs : Small ρ (fun j => arrayNorm (A j - fun a =>
      (siteProduct (m := fun _ => n) (y j).T (hy j).commute (B j) a).val)))
    (hreal : real → ∀ j, (G' j).map (starRingEnd ℂ) = G' j ∧
      ∀ a, let M := (siteProduct (m := fun _ => n) (y j).T (hy j).commute (B j) a).val
           M.map (starRingEnd ℂ) = M) :
    ∃ Y : (j : ℕ) → Arr ℂ (fun _ : Fin (d j) => n), (∀ j, AllCuts r (Y j)) ∧
      (real → ∀ j a, (Y j a).im = 0) ∧
      Small ρ (fun j => sqF (tensorModel (C j) (L j) (A j) - Y j)) := by
  classical
  obtain ⟨hu,_,hi⟩ := hg.inverse hρ
  let A' := fun j (a : Coord (fun _ => n) (P j ∪ E j)ᶜ) =>
    (siteProduct (m := fun _ => n) (y j).T (hy j).commute (B j) a).val
  let V := fun j => tensorModel ((y j).C * (G' j)⁻¹) (y j).L (A' j)
  have hC : Small ρ (fun j => frob (C j - (y j).C * (G' j)⁻¹)) := by
    have h := small_frob_mul_change hρ (fun j => C j * G j) (fun j => (y j).C)
      (fun j => (G j)⁻¹) (fun j => (G' j)⁻¹)
      (moderate_frob_mul hρ C G hc hg.moderate) hg.inv he hi
    have hid j : C j * G j * (G j)⁻¹ = C j := by
      rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (hg.unit j)),Matrix.mul_one]
    simpa only [hid] using h
  have he' := tensorModel_change (m := fun j (_ : Fin (d j)) => n) hρ hd C
    (fun j => (y j).C * (G' j)⁻¹) L (fun j => (y j).L) A A' hc hl ha hC hf hs
  refine ⟨fun j => if IsUnit (G' j) then V j else 0,?_,?_,?_⟩
  · intro j
    dsimp only
    split
    · rename_i hj
      exact tensorModel_exact_rank (m := fun _ : Fin (d j) => n) (E := E j) (P := P j)
        (y j).T (hy j).commute (y j).C (y j).L (G' j) (B j) (hmem j) hj (hr j)
    intro S
    rw [show flat S (0 : Arr ℂ (fun _ : Fin (d j) => n)) = 0 by rfl,Matrix.rank_zero]
    exact Nat.zero_le _
  · intro hr j a
    dsimp only
    split
    · rename_i hj
      obtain ⟨_,hC',hL'⟩ := (hy j).base hr
      have h1 : (y j).C.map (starRingEnd ℂ) = (y j).C :=
        Matrix.ext fun i k => Complex.conj_eq_iff_im.mpr (hC' i k)
      have h2 : (y j).L.map (starRingEnd ℂ) = (y j).L :=
        Matrix.ext fun i k => Complex.conj_eq_iff_im.mpr (hL' i k)
      exact tensorModel_real (m := fun _ : Fin (d j) => n) (E := E j) (P := P j)
        ((y j).C * (G' j)⁻¹) (y j).L (A' j)
        (by rw [Matrix.map_mul,h1,real_matrix_inverse hj (hreal hr j).1]) h2 (hreal hr j).2 a
    rfl
  apply he'.mono
  filter_upwards [hu] with j hj
  rw [ite_eq_left hj]

end SimApprox
end
end

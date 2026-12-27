module

public import SimApprox.Finish.Model

/-! # Error propagation in the final tensor model -/

@[expose] public section
noncomputable section
namespace SimApprox
open Filter Products Matrix

variable {ρ u v : ℕ → ℝ}

theorem Moderate.mul_small (hu : Moderate ρ u) (hv : Small ρ v) (hρ : IsScale ρ) :
    Small ρ (fun j => u j * v j) := by
  simpa only [mul_comm] using hv.mul_moderate hu hρ

theorem Small.square (hu : Small ρ u) (hρ : IsScale ρ) :
    Small ρ (fun j => u j ^ 2) := by
  simpa only [sq] using hu.mul_moderate hu.moderate hρ

theorem small_sqF_trans {F : Type} [RCLike F] {d : ℕ → ℕ} {m : (j : ℕ) → Fin (d j) → ℕ}
    (hρ : IsScale ρ) (X Y Z : (j : ℕ) → Arr F (m j))
    (hx : Small ρ (fun j => sqF (X j - Y j))) (hy : Small ρ (fun j => sqF (Y j - Z j))) :
    Small ρ (fun j => sqF (X j - Z j)) := by
  apply ((moderate_const hρ 2).mul_small (hx.add hy hρ) hρ).mono
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (sqF_nonneg _)]
  exact (sqF_triangle_sq _ _ _).trans (le_abs_self _)

section Matrices

variable {I J K : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)] [∀ j, Fintype (K j)]

theorem moderate_frob_perturb (hρ : IsScale ρ) (X Y : (j : ℕ) → Matrix (I j) (J j) ℂ)
    (hx : Moderate ρ (fun j => frob (X j))) (he : Small ρ (fun j => frob (X j - Y j))) :
    Moderate ρ (fun j => frob (Y j)) := by
  apply (hx.add he.moderate hρ).mono hρ
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (frob_nonneg _)]
  have hh := frob_add (X j) (-(X j - Y j))
  rw [frob_neg,← sub_eq_add_neg,sub_sub_cancel] at hh
  exact hh.trans (le_abs_self _)

theorem moderate_frob_mul (hρ : IsScale ρ) (X : (j : ℕ) → Matrix (I j) (J j) ℂ)
    (Y : (j : ℕ) → Matrix (J j) (K j) ℂ)
    (hx : Moderate ρ (fun j => frob (X j))) (hy : Moderate ρ (fun j => frob (Y j))) :
    Moderate ρ (fun j => frob (X j * Y j)) := by
  apply (hx.mul hy hρ).mono hρ
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (frob_nonneg _)]
  exact (frob_mul _ _).trans (le_abs_self _)

theorem small_frob_mul_change (hρ : IsScale ρ)
    (X X' : (j : ℕ) → Matrix (I j) (J j) ℂ) (Y Y' : (j : ℕ) → Matrix (J j) (K j) ℂ)
    (hx : Moderate ρ (fun j => frob (X j))) (hy : Moderate ρ (fun j => frob (Y j)))
    (he : Small ρ (fun j => frob (X j - X' j))) (hf : Small ρ (fun j => frob (Y j - Y' j))) :
    Small ρ (fun j => frob (X j * Y j - X' j * Y' j)) := by
  have hy' := moderate_frob_perturb hρ Y Y' hy hf
  apply ((hx.mul_small hf hρ).add (he.mul_moderate hy' hρ) hρ).mono
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (frob_nonneg _)]
  have h := frob_add (X j * (Y j - Y' j)) ((X j - X' j) * Y' j)
  refine le_trans ?_ (le_abs_self _)
  refine le_trans ?_ (h.trans (add_le_add (frob_mul _ _) (frob_mul _ _)))
  rw [Matrix.mul_sub,Matrix.sub_mul,sub_add_sub_cancel]

end Matrices

variable {r : ℕ} {d : ℕ → ℕ} {m : (j : ℕ) → Fin (d j) → ℕ}
    {P E : (j : ℕ) → Finset (Fin (d j))}

theorem small_tensorModel (h : ∀ j, Disjoint (P j) (E j))
    (C : (j : ℕ) → Matrix (Coord (m j) (E j)) (Fin r) ℂ)
    (L : (j : ℕ) → Matrix (Coord (m j) (P j)) (Fin r) ℂ)
    (A : (j : ℕ) → Coord (m j) (P j ∪ E j)ᶜ → Mat r)
    (hs : Small ρ (fun j => frob (C j) ^ 2 * (arrayNorm (A j) ^ 2 * frob (L j) ^ 2))) :
    Small ρ (fun j => sqF (tensorModel (C j) (L j) (A j))) := by
  apply hs.mono
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (sqF_nonneg _)]
  exact (sqF_tensorModel_le _ _ _ (h j)).trans (le_abs_self _)

theorem tensorModel_change (hρ : IsScale ρ) (h : ∀ j, Disjoint (P j) (E j))
    (C C' : (j : ℕ) → Matrix (Coord (m j) (E j)) (Fin r) ℂ)
    (L L' : (j : ℕ) → Matrix (Coord (m j) (P j)) (Fin r) ℂ)
    (A A' : (j : ℕ) → Coord (m j) (P j ∪ E j)ᶜ → Mat r)
    (hc : Moderate ρ (fun j => frob (C j))) (hl : Moderate ρ (fun j => frob (L j)))
    (ha : Moderate ρ (fun j => arrayNorm (A j))) (he : Small ρ (fun j => frob (C j - C' j)))
    (hf : Small ρ (fun j => frob (L j - L' j))) (hg : Small ρ (fun j => arrayNorm (A j - A' j))) :
    Small ρ (fun j => sqF (tensorModel (C j) (L j) (A j) -
      tensorModel (C' j) (L' j) (A' j))) := by
  have hc' := (moderate_frob_perturb hρ C C' hc he).pow hρ 2
  have hl' := (moderate_frob_perturb hρ L L' hl hf).pow hρ 2
  refine small_sqF_trans (m := m) hρ _ (fun j => tensorModel (C' j) (L j) (A j)) _ ?_ ?_
  · simp only [tensorModel_sub_C]
    exact small_tensorModel (m := m) h _ _ _ ((he.square hρ).mul_moderate
      ((ha.pow hρ 2).mul (hl.pow hρ 2) hρ) hρ)
  refine small_sqF_trans (m := m) hρ _ (fun j => tensorModel (C' j) (L' j) (A j)) _ ?_ ?_
  · simp only [tensorModel_sub_L]
    exact small_tensorModel (m := m) h _ _ _ (hc'.mul_small
      ((ha.pow hρ 2).mul_small (hf.square hρ) hρ) hρ)
  simp only [tensorModel_sub_A]
  exact small_tensorModel (m := m) h _ _ _ (hc'.mul_small
    ((hg.square hρ).mul_moderate hl' hρ) hρ)

end SimApprox
end
end

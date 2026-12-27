module

public import SimApprox.Products.Normalized
public import SimApprox.Products.Envelopes

/-! # Recomputing normalized products after perturbation

The coefficients at the individual sites are kept fixed. The input
generators, characters and projections change negligibly in every entry.
Both systems are required to satisfy only the primary identities in Laws.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products
open Filter

variable {ρ : ℕ → ℝ} {r : ℕ} {I : ℕ → Type} {κ α H : Type}

structure Perturbation (ρ : ℕ → ℝ) (x y : ℕ → ℂ) : Prop where
  moderate : Moderate ρ (fun j => ‖x j‖)
  small : Small ρ (fun j => ‖x j - y j‖)

theorem Perturbation.stable {x y : ℕ → ℂ} (h : Perturbation ρ x y) (hρ : IsScale ρ) :
    Stable ρ (fun j (_ : I j) => x j) (fun j _ => y j) := by
  refine Stable.fixed h.moderate ?_ h.small
  apply (h.moderate.add h.small.moderate hρ).mono hρ
  refine Eventually.of_forall fun j => ?_
  rw [abs_norm]
  exact (show ‖y j‖ ≤ ‖x j‖ + ‖x j - y j‖ by
    simpa only [sub_sub_cancel] using norm_sub_le (x j) (x j - y j)).trans (le_abs_self _)

variable [∀ j, Fintype (I j)] [Fintype κ] [Fintype α] [DecidableEq α] [Fintype H]
  {T T' : ℕ → κ → Mat r} {P P' : ℕ → H → Mat r} {lam lam' : ℕ → H → κ → ℂ}
  {c : (j : ℕ) → I j → α → κ → ℂ}

omit [Fintype H] [Fintype α] in
/-- The evaluation and slice entries are polynomial in the unchanged
coefficients and the corresponding character or generator. -/
theorem stable_evaluation (hρ : IsScale ρ)
    (hc : ∀ a l, UniformModerate ρ (fun j i => ‖c j i a l‖))
    (hl : ∀ h l, Perturbation ρ (fun j => lam j h l) (fun j => lam' j h l))
    (a₀ : α) (h : H) (a : α) :
    Stable ρ (fun j i => primaryEval (lam j) (c j i) a₀ h a)
      (fun j i => primaryEval (lam' j) (c j i) a₀ h a) := by
  by_cases ha : a = a₀
  · simpa only [ha,primaryEval_base] using (Stable.const (I := I) hρ 1)
  simp only [primaryEval,ite_eq_right ha]
  exact Stable.sum hρ (fun j i l => c j i a l * lam j h l)
    (fun j i l => c j i a l * lam' j h l)
    (fun l => (Stable.same hρ (hc a l)).mul ((hl h l).stable hρ) hρ)

omit [Fintype α] in
theorem stable_slice (hρ : IsScale ρ)
    (hc : ∀ a l, UniformModerate ρ (fun j i => ‖c j i a l‖))
    (ht : ∀ l b t, Perturbation ρ (fun j => T j l b t) (fun j => T' j l b t))
    (a₀ a : α) (b t : Fin r) :
    Stable ρ (fun j i => primarySlice (T j) (c j i) a₀ a b t)
      (fun j i => primarySlice (T' j) (c j i) a₀ a b t) := by
  by_cases ha : a = a₀
  · simpa only [ha,primarySlice_base] using (Stable.const (I := I) hρ ((1 : Mat r) b t))
  simp only [primarySlice,ite_eq_right ha,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Stable.sum hρ (fun j i l => c j i a l * T j l b t)
    (fun j i l => c j i a l * T' j l b t)
    (fun l => (Stable.same hρ (hc a l)).mul ((ht l b t).stable hρ) hρ)

/-- Entrywise stability of the full data entering the truncated expansion. -/
theorem stable_normalization (hρ : IsScale ρ)
    (hc : ∀ a l, UniformModerate ρ (fun j i => ‖c j i a l‖))
    (ht : ∀ l b t, Perturbation ρ (fun j => T j l b t) (fun j => T' j l b t))
    (hl : ∀ h l, Perturbation ρ (fun j => lam j h l) (fun j => lam' j h l))
    (hp : ∀ h b t, Perturbation ρ (fun j => P j h b t) (fun j => P' j h b t)) (a₀ : α) :
    StableSites ρ (fun j => normalizedSites (T j) (lam j) (P j) (c j) a₀)
      (fun j => normalizedSites (T' j) (lam' j) (P' j) (c j) a₀) := by
  let m (j : ℕ) (i : I j) := primaryEval (lam j) (c j i) a₀
  let m' (j : ℕ) (i : I j) := primaryEval (lam' j) (c j i) a₀
  let M (j : ℕ) (i : I j) := primarySlice (T j) (c j i) a₀
  let M' (j : ℕ) (i : I j) := primarySlice (T' j) (c j i) a₀
  have he := stable_evaluation hρ hc hl a₀
  have hs (h) : Stable ρ (fun j i => (primaryScale (m j i) h : ℂ)⁻¹)
      (fun j i => (primaryScale (m' j i) h : ℂ)⁻¹) :=
    Stable.inv_vecNorm hρ (fun j i => m j i h) (fun j i => m' j i h) (he h)
      (fun j i => primaryScale_ge_one a₀ (primaryEval_base _ _ _) h)
      (fun j i => primaryScale_ge_one a₀ (primaryEval_base _ _ _) h)
  refine ⟨fun h b t => (hp h b t).stable hρ,fun h a => (hs h).mul (he h a) hρ,?_⟩
  intro h a b t
  let X (j : ℕ) (i : I j) (s : Fin r) :=
    (M j i a b s - m j i h a * (1 : Mat r) b s) * P j h s t
  let Y (j : ℕ) (i : I j) (s : Fin r) :=
    (M' j i a b s - m' j i h a * (1 : Mat r) b s) * P' j h s t
  have hm := Stable.sum hρ X Y (fun s =>
    ((stable_slice hρ hc ht a₀ a b s).sub ((he h a).mul
      (Stable.const hρ ((1 : Mat r) b s)) hρ) hρ).mul ((hp h s t).stable hρ) hρ)
  exact (hs h).mul hm hρ

variable [DecidableEq H]

/-- Lemma 6.1. Recompute all normalized products with the same coefficients.
The same two scalar bounds apply simultaneously to every ordered selection
of at most D sites, including the empty selection. -/
theorem recomputed_products {D : ℕ → ℕ} (hρ : IsScale ρ) (hr : 0 < r)
    (hd : Moderate ρ (fun j => (D j : ℝ)))
    (hc : ∀ a l, UniformModerate ρ (fun j i => ‖c j i a l‖))
    (ht : ∀ l b t, Perturbation ρ (fun j => T j l b t) (fun j => T' j l b t))
    (hl : ∀ h l, Perturbation ρ (fun j => lam j h l) (fun j => lam' j h l))
    (hp : ∀ h b t, Perturbation ρ (fun j => P j h b t) (fun j => P' j h b t))
    (h : ∀ j, Laws (T j) (lam j) (P j)) (h' : ∀ j, Laws (T' j) (lam' j) (P' j))
    (a₀ : α) :
    let F := fun j => normalizedSites (T j) (lam j) (P j) (c j) a₀
    let F' := fun j => normalizedSites (T' j) (lam' j) (P' j) (c j) a₀
    ∃ b ε : ℕ → ℝ, Moderate ρ b ∧ Small ρ ε ∧
      ∀ j d, d ≤ D j → ∀ e : Fin d → I j,
        arrayNorm ((F j).block e) ≤ b j ∧ arrayNorm ((F j).block e - (F' j).block e) ≤ ε j :=
  (stable_normalization hρ hc ht hl hp a₀).products hρ hr hd
    (fun j => normalized_valid hr (h j) (c j) a₀)
    (fun j => normalized_valid hr (h' j) (c j) a₀)

end SimApprox.Products
end
end

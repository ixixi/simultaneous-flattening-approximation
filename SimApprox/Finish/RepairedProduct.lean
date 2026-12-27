module

public import SimApprox.Finish.CorrectedSites

/-! # Passing from repaired variables to the full product on regular sites -/

@[expose] public section
noncomputable section
namespace SimApprox
open Products Matrix Filter

variable {κ H : Type} [Fintype κ] [Fintype H] [DecidableEq H] {real : Prop}
  {π : Equiv.Perm H} {n r s : ℕ} {d k l m : ℕ → ℕ} {ρ : ℕ → ℝ}
  {P E : (j : ℕ) → Finset (Fin (d j))}
  {x y : (j : ℕ) → CutTuple κ H n r (E j) (P j)}
  {c : (j : ℕ) → ↥((P j ∪ E j)ᶜ) → Fin n → κ → ℂ}

/-- The product estimates hold directly on the original physical coordinates. -/
theorem repaired_product (hρ : IsScale ρ) (hr : 0 < r)
    (hd : Moderate ρ (fun j => (d j : ℝ)))
    (hx : ∀ j, (x j).Valid real π) (hy : ∀ j, (y j).Valid real π)
    (hc : ∀ a z, UniformModerate ρ (fun j i => ‖c j i a z‖))
    (ht : ∀ z b t, Perturbation ρ (fun j => (x j).T z b t) (fun j => (y j).T z b t))
    (hl : ∀ h z, Perturbation ρ (fun j => (x j).lam h z) (fun j => (y j).lam h z))
    (hp : ∀ h b t, Perturbation ρ (fun j => (x j).P h b t) (fun j => (y j).P h b t))
    (a₀ : Fin n)
    (B : (j : ℕ) → ↥((P j ∪ E j)ᶜ) → Fin n → Algebra.adjoin ℂ (Set.range (x j).T))
    (hB : ∀ j i a, (normalizedSites (x j).T (x j).lam (x j).P (c j) a₀).B i a =
      (B j i a).val) :
    let A := fun j a => (siteProduct (m := fun _ => n) (x j).T (hx j).commute (B j) a).val
    let A' := fun j a => (siteProduct (m := fun _ => n) (y j).T (hy j).commute
      ((hy j).normalizedLetter (c j) a₀) a).val
    Moderate ρ (fun j => arrayNorm (A j)) ∧ Small ρ (fun j => arrayNorm (A j - A' j)) := by
  intro A A'
  let F := fun j => normalizedSites (x j).T (x j).lam (x j).P (c j) a₀
  let F' := fun j => normalizedSites (y j).T (y j).lam (y j).P (c j) a₀
  let G := fun j => (P j ∪ E j)ᶜ
  let e := fun j => (Fintype.equivFin ↥(G j)).symm
  have hk (j) : Fintype.card ↥(G j) ≤ d j := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  obtain ⟨b,ε,hb,hε,he⟩ := recomputed_products hρ hr hd hc ht hl hp
    (fun j => laws_of_primary (hx j).primary) (fun j => laws_of_primary (hy j).primary) a₀
  constructor
  · apply hb.mono hρ
    refine Eventually.of_forall fun j => ?_
    have h : arrayNorm (A j) = arrayNorm ((F j).block (e j)) :=
      arrayNorm_siteProduct _ (hx j).commute (B j) _ (hB j) (e j)
    rw [abs_of_nonneg (arrayNorm_nonneg _),h]
    exact (he j _ (hk j) (e j)).1.trans (le_abs_self _)
  · apply hε.mono
    refine Eventually.of_forall fun j => ?_
    have h : arrayNorm (A j - A' j) = arrayNorm ((F j).block (e j) - (F' j).block (e j)) :=
      arrayNorm_siteProduct_sub _ (hx j).commute (B j) _ (hB j) _ (hy j).commute
        ((hy j).normalizedLetter (c j) a₀) _ ((hy j).normalizedLetter_eq (c j) a₀) (e j)
    rw [abs_of_nonneg (arrayNorm_nonneg _),h]
    exact (he j _ (hk j) (e j)).2.trans (le_abs_self _)

/-- Use the repaired tuple, the original coefficients and the original
functional to obtain the single tensor in the final reconstruction. -/
theorem reconstruct_after_repair [Nonempty H] (hρ : IsScale ρ) (hr : 0 < r)
    (hd : Moderate ρ (fun j => (d j : ℝ))) (hPE : ∀ j, Disjoint (P j) (E j))
    (hx : ∀ j, (x j).Valid real π) (hy : ∀ j, (y j).Valid real π)
    (hC : Moderate ρ (fun j => frob (x j).C)) (hL : Moderate ρ (fun j => frob (x j).L))
    (hc : ∀ a z, UniformModerate ρ (fun j i => ‖c j i a z‖))
    (hreal : real → ∀ j i a z, (c j i a z).im = 0)
    (ht : ∀ z b t, Perturbation ρ (fun j => (x j).T z b t) (fun j => (y j).T z b t))
    (hl : ∀ h z, Perturbation ρ (fun j => (x j).lam h z) (fun j => (y j).lam h z))
    (hp : ∀ h b t, Perturbation ρ (fun j => (x j).P h b t) (fun j => (y j).P h b t))
    (a₀ : Fin n)
    (B : (j : ℕ) → ↥((P j ∪ E j)ᶜ) → Fin n → Algebra.adjoin ℂ (Set.range (x j).T))
    (hB : ∀ j i a, (normalizedSites (x j).T (x j).lam (x j).P (c j) a₀).B i a =
      (B j i a).val)
    (hk : ∀ j, k j ≤ s) (hl' : ∀ j, l j ≤ s) (hm : Moderate ρ (fun j => (m j : ℝ)))
    (u : (j : ℕ) → Fin (k j) → ↥((P j ∪ E j)ᶜ))
    (v : (j : ℕ) → Fin (l j) → ↥((P j ∪ E j)ᶜ))
    (e : (j : ℕ) → Fin (m j) → ↥((P j ∪ E j)ᶜ))
    (f : (j : ℕ) → (Fin (m j) → Fin n) → ℝ)
    (hg : ∀ j, (normalizedSites (x j).T (x j).lam (x j).P (c j) a₀).GoodJoint (e j) (f j))
    (hrank : ∀ j, ∀ S ⊆ P j ∪ E j, (coreMatrix (y j).T (y j).C (y j).L S).rank ≤ r)
    (he : Small ρ (fun j => frob ((x j).C *
      (normalizedSites (x j).T (x j).lam (x j).P (c j) a₀).coreFactor
        a₀ (u j) (v j) (e j) (f j) - (y j).C)))
    (hf : Small ρ (fun j => frob ((x j).L - (y j).L))) :
    let A := fun j a => (siteProduct (m := fun _ => n) (x j).T (hx j).commute (B j) a).val
    ∃ Y : (j : ℕ) → Arr ℂ (fun _ : Fin (d j) => n), (∀ j, AllCuts r (Y j)) ∧
      (real → ∀ j a, (Y j a).im = 0) ∧
      Small ρ (fun j => sqF (tensorModel (x j).C (x j).L (A j) - Y j)) := by
  intro A
  let F := fun j => normalizedSites (x j).T (x j).lam (x j).P (c j) a₀
  let F' := fun j => normalizedSites (y j).T (y j).lam (y j).P (c j) a₀
  let G := fun j => (F j).coreFactor a₀ (u j) (v j) (e j) (f j)
  let G' := fun j => (F' j).coreFactor a₀ (u j) (v j) (e j) (f j)
  have hG : StableUnit ρ G G' := stable_coreFactor hρ hr hc ht hl hp
    (fun j => laws_of_primary (hx j).primary) (fun j => laws_of_primary (hy j).primary)
    a₀ hk hl' hm u v e f hg
  obtain ⟨ha,hs⟩ := repaired_product hρ hr hd hx hy hc ht hl hp a₀ B hB
  refine reconstruct hρ hPE (fun j => (x j).C) (fun j => (x j).L) A G G' y hy
    (fun j => (hy j).normalizedLetter (c j) a₀) hC hL ha hG
    (fun j => (hy j).factor_mem _ _ _ _ _ _) hrank he hf hs ?_
  intro h j
  have hh := ((hy j).normalized_real h (c j) (hreal h j) a₀).site
  refine ⟨Sites.coreFactor_real hh _ _ _ _ _,?_⟩
  intro a
  let w := (Fintype.equivFin ↥((P j ∪ E j)ᶜ)).symm
  dsimp only
  rw [siteProduct_eq_block _ (hy j).commute ((hy j).normalizedLetter (c j) a₀)
    (F' j) ((hy j).normalizedLetter_eq (c j) a₀) w a]
  exact Sites.block_real hh _ _

end SimApprox
end
end

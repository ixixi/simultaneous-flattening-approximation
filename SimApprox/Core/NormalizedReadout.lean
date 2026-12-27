module

public import SimApprox.Core.PivotReadout
public import SimApprox.Products.CoreFactor

/-! # Both short blocks of the normalized model

The two index maps are chosen before the contraction and polynomial
repair. Each block uses the base slice at all unused sites. Thus its
normalizing factor agrees with the ordered base product used for
perturbations of the polynomial tuple.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Finset Products
open scoped IsMulCommutative

variable {H : Type} {r d n l : ℕ} {G U : Finset (Fin d)}

/-- Enumerate the sites of a physical subblock inside the ambient set. -/
def orderedSites (hU : U ⊆ G) : Fin (Fintype.card (↥U)) → ↥G :=
  blockSites hU (Fintype.equivFin _).symm

theorem baseBlock_eq_siteScale (T : Fin l → Mat r) (hT : ∀ a b, Commute (T a) (T b))
    (F : Sites (↥G) (Fin n) H r) (a₀ : Fin n)
    (D : ↥G → Algebra.adjoin ℂ (Set.range T))
    (h : ∀ i, F.B i a₀ = (D i).val) (hU : U ⊆ G) :
    F.baseBlock a₀ (orderedSites hU) = siteScale T hT D hU := by
  let _ := comm_adjoin T hT
  let e := (Fintype.equivFin (↥U)).symm
  let Z : ↥U → Algebra.adjoin ℂ (Set.range T) := fun i => D ⟨i.val,hU i.property⟩
  have he : (∏ i, Z i) = (List.ofFn fun i => Z (e i)).prod := by
    rw [List.prod_ofFn]
    exact (e.prod_comp Z).symm
  change _ = (Algebra.adjoin ℂ (Set.range T)).val (∏ i, Z i)
  rw [he,map_list_prod,List.map_ofFn]
  simp only [Sites.baseBlock,Sites.block,longProduct,h]
  rfl

section Halves

variable [Fintype H] {ρ η C : ℕ → ℝ} {d : ℕ → ℕ} {G : (j : ℕ) → Finset (Fin (d j))}
    {J : ℕ → Type} {A : (j : ℕ) → J j → Mat r}
    {site : (j : ℕ) → J j → Finset (Fin (d j))}
    {p : (j : ℕ) → Fin (2*r^2) → Fin l → J j}
    {c : (j : ℕ) → Fin (2*r^2) → J j → Fin l → ℂ}
    {label : (j : ℕ) → ↥(G j) → Fin n → J j} {a₀ : Fin n}
    {T : ℕ → Fin l → Mat r} {Q : ℕ → H → Mat r} {lam : ℕ → H → Fin l → ℂ}

/-- The site coefficients resulting from the fixed raw pivot group are
uniformly moderate. -/
theorem uniform_pivotCoeffs (hC : Moderate ρ C)
    (h : ∀ j, SpanGroups (generatorColumns (A j)) (site j) (G j)ᶜ (p j) (c j) (C j) (η j))
    (b : Fin (2*r^2)) (a : Fin n) (i : Fin l) :
    UniformModerate ρ (fun j v => ‖pivotCoeffs (label j) (c j) b v a i‖) := by
  refine ⟨C,hC,fun j v => ?_⟩
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (h j).coeff _ _ _

/-- The two sets of physical sites and their word functionals. -/
theorem normalized_readout_halves (hρ : IsScale ρ) (hl : l ≤ r^2)
    (hC : Moderate ρ C) (hη : Small ρ η)
    (h : ∀ j, SpanGroups (generatorColumns (A j)) (site j) (G j)ᶜ (p j) (c j) (C j) (η j))
    (hs : ∀ j v, (site j v).card ≤ 1)
    (hv : ∀ j, SiteLabels (A j) (site j) (label j) a₀)
    (b : Fin (2*r^2)) (hT : ∀ j i k, Commute (T j i) (T j k))
    (ht : ∀ a x y, Moderate ρ (fun j => ‖T j a x y‖))
    (hc : ∀ a x y, Small ρ (fun j => ‖A j (p j b a) x y - T j a x y‖))
    (hq : ∀ h x y, Moderate ρ (fun j => ‖Q j h x y‖))
    (hm : ∀ h a, Moderate ρ (fun j => ‖lam j h a‖))
    (hQ : ∀ j h, Q j h ∈ Algebra.adjoin ℂ (Set.range (T j)))
    (B : (j : ℕ) → ↥(G j) → Fin n → Algebra.adjoin ℂ (Set.range (T j)))
    (hB : ∀ j i a, (normalizedSites (T j) (lam j) (Q j)
      (pivotCoeffs (label j) (c j) b) a₀).B i a = (B j i a).val) :
    let F := fun j => normalizedSites (T j) (lam j) (Q j) (pivotCoeffs (label j) (c j) b) a₀
    ∃ (U V : (j : ℕ) → Finset (Fin (d j))) (hU : ∀ j, U j ⊆ G j) (hV : ∀ j, V j ⊆ G j),
      (∀ j, Disjoint (U j) (V j)) ∧
      (∀ j, Fintype.card (↥(U j)) ≤ (r^2)^2) ∧
      (∀ j, Fintype.card (↥(V j)) ≤ (r^2)^2) ∧
      HasWordReadout ρ (fun j => siteBlock (m := fun _ => n) (T j) (hT j) (B j) (hU j))
        (fun j => (F j).baseBlock a₀ (orderedSites (hU j))) T ∧
      HasWordReadout ρ (fun j => siteBlock (m := fun _ => n) (T j) (hT j) (B j) (hV j))
        (fun j => (F j).baseBlock a₀ (orderedSites (hV j))) T := by
  intro F
  let u := fun j => pivotCoeffs (label j) (c j) b
  let M := fun j => pivotSlice (T j) (u j) a₀
  let D : (j : ℕ) → ↥(G j) → Algebra.adjoin ℂ (Set.range (T j)) :=
    fun j i => ⟨primaryD (Q j) (primaryEval (lam j) (u j i) a₀),primaryD_mem (hQ j) _⟩
  have hd (j i) : (F j).B i a₀ = (D j i).val := by
    simp only [F,D,u,normalizedSites,primaryB,primarySlice_base,Matrix.one_mul]
  have he (j) : B j = fun i a => M j i a * D j i := by
    funext i a
    exact Subtype.ext (hB j i a).symm
  have hD := (uniform_normalization hρ Q lam u hq hm
    (uniform_pivotCoeffs (label := label) hC h b) a₀).2.1
  let W := fun (σ : Fin (r^2) ↪ Fin (2*r^2)) j => letterSites (site j) (p j) σ
  have hw (σ) (hW : ∀ j, W σ j ⊆ G j) (hN : ∀ j, (W σ j).card ≤ (r^2)^2) :
      HasWordReadout ρ (fun j => siteBlock (m := fun _ => n) (T j) (hT j) (B j) (hW j))
        (fun j => (F j).baseBlock a₀ (orderedSites (hW j))) T := by
    simp_rw [he,fun j => baseBlock_eq_siteScale _ (hT j) (F j) a₀ (D j) (hd j) (hW j)]
    exact hasWordReadout_pivots hρ hC hη h hv σ b hT ht hc D hW
      (siteScale_moderate hT D hρ hW hN hD)
  obtain ⟨σ,τ,hh⟩ := span_halves h hs hl
  have hU (j) : W σ j ⊆ G j := by
    simpa only [compl_compl] using subset_compl_iff_disjoint_right.mpr (hh j).2.1
  have hV (j) : W τ j ⊆ G j := by
    simpa only [compl_compl] using subset_compl_iff_disjoint_right.mpr (hh j).2.2.1
  have hN := fun j => (hh j).2.2.2.1
  have hN' := fun j => (hh j).2.2.2.2
  exact ⟨W σ,W τ,hU,hV,fun j => (hh j).1,fun j => by rw [Fintype.card_coe]; exact hN j,
    fun j => by rw [Fintype.card_coe]; exact hN' j,hw σ hU hN,hw τ hV hN'⟩

end Halves
end SimApprox
end
end

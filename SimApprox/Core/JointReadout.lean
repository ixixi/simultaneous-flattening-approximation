module

public import SimApprox.Core.NormalizedReadout
public import SimApprox.Finish.Model

/-! # A single joint functional for every exceptional cut

Everything here uses the original normalized sites. The two short ordered
products, the order of the residual block and its real sign functional
remain fixed when the tuple of polynomial data is subsequently repaired.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Finset Products

variable {H : Type} [Fintype H] {ρ : ℕ → ℝ} {n l r : ℕ} {d : ℕ → ℕ}
    {P E U V : (j : ℕ) → Finset (Fin (d j))}
    {T : ℕ → Fin l → Mat r} {Q : ℕ → H → Mat r} {lam : ℕ → H → Fin l → ℂ}
    {C : (j : ℕ) → Matrix (Coord (fun _ => n) (E j)) (Fin r) ℂ}
    {L : (j : ℕ) → Matrix (Coord (fun _ => n) (P j)) (Fin r) ℂ}
    {ε : ℕ → ℝ}

private theorem matrixSqF_moderate_of_frob {I J : ℕ → Type}
    [∀ j, Fintype (I j)] [∀ j, Fintype (J j)] {A : (j : ℕ) → Matrix (I j) (J j) ℂ}
    (hρ : IsScale ρ) (hm : Moderate ρ (fun j => frob (A j))) :
    Moderate ρ (fun j => matrixSqF (A j)) := by
  simpa only [frob_sq] using hm.pow hρ 2

/-- Use the selected functional on the residual block in the same order
as in the inverse estimate. The resulting matrix is exactly the core
factor introduced for polynomial repair. -/
theorem ordered_joint_readout (hρ : IsScale ρ) (hPE : ∀ j, Disjoint (P j) (E j))
    (hU : ∀ j, U j ⊆ (P j ∪ E j)ᶜ) (hV : ∀ j, V j ⊆ (P j ∪ E j)ᶜ)
    (hUV : ∀ j, Disjoint (U j) (V j))
    (hT : ∀ j i k, Commute (T j i) (T j k))
    (B : (j : ℕ) → ↥((P j ∪ E j)ᶜ) → Fin n → Algebra.adjoin ℂ (Set.range (T j)))
    (F : (j : ℕ) → Sites (↥((P j ∪ E j)ᶜ)) (Fin n) H r)
    (hB : ∀ j i a, (F j).B i a = (B j i a).val)
    (hC : Moderate ρ (fun j => frob (C j))) (hL : Moderate ρ (fun j => frob (L j)))
    (hcut : ∀ j, Cutwise r (tensorModel (C j) (L j) (fun a =>
      (siteProduct (m := fun _ => n) (T j) (hT j) (B j) a).val)) (ε j))
    (hε : Small ρ ε) (a₀ : Fin n)
    (h₁ : HasWordReadout ρ (fun j => siteBlock (m := fun _ => n) (T j) (hT j) (B j) (hU j))
        (fun j => (F j).baseBlock a₀ (orderedSites (hU j))) T)
    (h₂ : HasWordReadout ρ (fun j => siteBlock (m := fun _ => n) (T j) (hT j) (B j) (hV j))
        (fun j => (F j).baseBlock a₀ (orderedSites (hV j))) T)
    {W : (j : ℕ) → Finset (Fin (d j))}
    (hw : W = fun j => (P j ∪ E j)ᶜ \ (U j ∪ V j))
    (hW : ∀ j, W j ⊆ (P j ∪ E j)ᶜ)
    (f : (j : ℕ) → (Fin (Fintype.card (↥(W j))) → Fin n) → ℝ)
    (hg : ∀ j, (F j).GoodJoint (orderedSites (hW j)) (f j))
    (hZ : Moderate ρ (fun j => frob ((F j).jointMatrix (orderedSites (hW j)) (f j)))) :
    let A := fun j => (F j).coreFactor a₀ (orderedSites (hU j)) (orderedSites (hV j))
      (orderedSites (hW j)) (f j)
    ∃ δ, Small ρ δ ∧ ∀ j S, S ⊆ P j ∪ E j →
      ∃ M : Matrix (Coord (fun _ => n) S × Word (Fin l) (r^2))
        (Coord (fun _ => n) ((P j ∪ E j) \ S) × Word (Fin l) (r^2)) ℂ, M.rank ≤ r ∧
        ∀ x y, ‖coreMatrix (T j) (C j * A j) (L j) S x y - M x y‖ ≤ δ j := by
  subst W
  intro A
  let e := fun j => (Fintype.equivFin (↥((P j ∪ E j)ᶜ \ (U j ∪ V j)))).symm
  let g := fun j => blockFunctional (e j) (f j)
  have hD (j) : (F j).baseBlock a₀ (orderedSites (hV j)) ∈ Algebra.adjoin ℂ (Set.range (T j)) :=
    Sites.baseBlock_mem ((Algebra.adjoin ℂ (Set.range (T j))).restrictScalars ℝ)
      (fun i a => (hB j i a).symm ▸ (B j i a).property) _ _
  have he (j) :
      contractMatrices (g j) (siteBlock (m := fun _ => n) (T j) (hT j) (B j) (hW j)) =
        (F j).jointMatrix (orderedSites (hW j)) (f j) :=
    contract_siteBlock_eq_joint _ (hT j) (B j) (F j) (hB j) (hW j) (e j) (f j)
  have hz : Moderate ρ (fun j => matrixSqF
      (contractMatrices (g j) (siteBlock (m := fun _ => n) (T j) (hT j) (B j) (hW j)))) := by
    simp_rw [he]
    exact matrixSqF_moderate_of_frob hρ hZ
  have h := two_sided_site_readout (m := fun _ _ => n) (f := g) (C := C) (L := L)
    hρ hPE hU hV hUV hT B hD (fun _ _ => rfl) hcut hε
    (fun j => blockFunctional_unit (e j) (hg j).unit)
    (matrixSqF_moderate_of_frob hρ hC) (matrixSqF_moderate_of_frob hρ hL) hz h₁ h₂
  simp_rw [he] at h
  exact h


private theorem self_perturb {x : ℕ → ℂ} (hρ : IsScale ρ)
    (hx : Moderate ρ (fun j => ‖x j‖)) : Perturbation ρ x x :=
  ⟨hx,by simpa using small_zero hρ⟩

/-- From the original span groups, the primary data and the product
model estimate to the simultaneous input for the bounded repair. The same
real functional is returned for use after correction of the tuple. -/
theorem normalized_joint_readout [DecidableEq H] [Nonempty H]
    {J : ℕ → Type} {A : (j : ℕ) → J j → Mat r}
    {site : (j : ℕ) → J j → Finset (Fin (d j))}
    {p : (j : ℕ) → Fin (2*r^2) → Fin l → J j}
    {c : (j : ℕ) → Fin (2*r^2) → J j → Fin l → ℂ}
    {label : (j : ℕ) → ↥((P j ∪ E j)ᶜ) → Fin n → J j} {a₀ : Fin n}
    {R η : ℕ → ℝ} (hρ : IsScale ρ) (hr : 0 < r) (hl : l ≤ r^2)
    (hd : Moderate ρ (fun j => (d j : ℝ))) (hPE : ∀ j, Disjoint (P j) (E j))
    (hR : Moderate ρ R) (hη : Small ρ η)
    (h : ∀ j, SpanGroups (generatorColumns (A j)) (site j) ((P j ∪ E j)ᶜ)ᶜ
      (p j) (c j) (R j) (η j))
    (hs : ∀ j v, (site j v).card ≤ 1)
    (hv : ∀ j, SiteLabels (A j) (site j) (label j) a₀)
    (b : Fin (2*r^2)) (hT : ∀ j i k, Commute (T j i) (T j k))
    (ht : ∀ a x y, Moderate ρ (fun j => ‖T j a x y‖))
    (hc : ∀ a x y, Small ρ (fun j => ‖A j (p j b a) x y - T j a x y‖))
    (hq : ∀ h x y, Moderate ρ (fun j => ‖Q j h x y‖))
    (hm : ∀ h a, Moderate ρ (fun j => ‖lam j h a‖))
    (hQ : ∀ j, PrimaryDecomposition (T j) (lam j) (Q j))
    (B : (j : ℕ) → ↥((P j ∪ E j)ᶜ) → Fin n → Algebra.adjoin ℂ (Set.range (T j)))
    (hB : ∀ j i a, (normalizedSites (T j) (lam j) (Q j)
      (pivotCoeffs (label j) (c j) b) a₀).B i a = (B j i a).val)
    (hC : Moderate ρ (fun j => frob (C j))) (hL : Moderate ρ (fun j => frob (L j)))
    (hcut : ∀ j, Cutwise r (tensorModel (C j) (L j) (fun a =>
      (siteProduct (m := fun _ => n) (T j) (hT j) (B j) a).val)) (ε j)) (hε : Small ρ ε) :
    let F := fun j => normalizedSites (T j) (lam j) (Q j) (pivotCoeffs (label j) (c j) b) a₀
    ∃ (k₁ k₂ k₀ : ℕ → ℕ) (u : (j : ℕ) → Fin (k₁ j) → ↥((P j ∪ E j)ᶜ))
      (v : (j : ℕ) → Fin (k₂ j) → ↥((P j ∪ E j)ᶜ))
      (e : (j : ℕ) → Fin (k₀ j) → ↥((P j ∪ E j)ᶜ))
      (f : (j : ℕ) → (Fin (k₀ j) → Fin n) → ℝ),
      let Z := fun j => (F j).coreFactor a₀ (u j) (v j) (e j) (f j)
      (∀ j, k₁ j ≤ (r^2)^2) ∧ (∀ j, k₂ j ≤ (r^2)^2) ∧
      Moderate ρ (fun j => (k₀ j : ℝ)) ∧ (∀ j, (F j).GoodJoint (e j) (f j)) ∧
      (∀ j, IsUnit (Z j)) ∧ Moderate ρ (fun j => frob (Z j)) ∧
      Moderate ρ (fun j => frob ((Z j)⁻¹)) ∧
      ∃ δ, Small ρ δ ∧ ∀ j S, S ⊆ P j ∪ E j →
      ∃ M : Matrix (Coord (fun _ => n) S × Word (Fin l) (r^2))
        (Coord (fun _ => n) ((P j ∪ E j) \ S) × Word (Fin l) (r^2)) ℂ, M.rank ≤ r ∧
        ∀ x y, ‖coreMatrix (T j) (C j * Z j) (L j) S x y - M x y‖ ≤ δ j := by
  intro F
  obtain ⟨U,V,hU,hV,hUV,hu,hv',h₁,h₂⟩ := normalized_readout_halves
    hρ hl hR hη h hs hv b hT ht hc hq hm (fun j => (hQ j).1) B hB
  let W := fun j => (P j ∪ E j)ᶜ \ (U j ∪ V j)
  have hW : ∀ j, W j ⊆ (P j ∪ E j)ᶜ := fun _ => sdiff_subset
  have hw : Moderate ρ (fun j => (Fintype.card (↥(W j)) : ℝ)) := by
    apply hd.mono hρ
    refine Filter.Eventually.of_forall fun j => ?_
    simp only [Nat.abs_cast,Fintype.card_coe]
    exact_mod_cast ((card_le_univ (W j)).trans_eq (Fintype.card_fin _))
  have hu' := uniform_pivotCoeffs (label := label) hR h b
  have hq' := fun j => laws_of_primary (hQ j)
  obtain ⟨f,hg,hunit,hZ,hi⟩ := exists_coreFactor hρ hr hu' ht hm hq hq' a₀ hu hv' hw
    (fun j => orderedSites (hU j)) (fun j => orderedSites (hV j)) (fun j => orderedSites (hW j))
  refine ⟨_,_,_,_,_,_,f,hu,hv',hw,hg,hunit,hZ,hi,?_⟩
  have hstable := stable_normalization hρ hu' (fun a x y => self_perturb hρ (ht a x y))
    (fun i a => self_perturb hρ (hm i a)) (fun i x y => self_perturb hρ (hq i x y)) a₀
  have hvalid (j) : (F j).Valid := normalized_valid hr (hq' j) _ _
  have hj := hstable.jointMatrix hρ hr hw hvalid hvalid (fun j => orderedSites (hW j)) f hg
  exact ordered_joint_readout hρ hPE hU hV hUV hT B F hB hC hL hcut hε a₀ h₁ h₂ rfl hW f hg
    hj.moderate

end SimApprox
end
end

module

public import SimApprox.Core.JointReadout
public import SimApprox.Finish.FinalRepair

/-! # From repeated generators to a common exact approximation -/

@[expose] public section
noncomputable section
namespace SimApprox
open Products Matrix

variable {H : Type} [Fintype H] [DecidableEq H] [Nonempty H] {π : Equiv.Perm H} {real : Prop}
  {ρ R η ε : ℕ → ℝ} {n l r bound : ℕ} {d : ℕ → ℕ}
  {P E : (j : ℕ) → Finset (Fin (d j))}

/-- Read words on disjoint blocks, contract the remaining sites, repair
the bounded core equations and reconstruct over the original field. -/
theorem finish_readout {J : ℕ → Type} {A : (j : ℕ) → J j → Mat r}
    {site : (j : ℕ) → J j → Finset (Fin (d j))}
    {p : (j : ℕ) → Fin (2*r^2) → Fin l → J j}
    {c : (j : ℕ) → Fin (2*r^2) → J j → Fin l → ℂ}
    {label : (j : ℕ) → ↥((P j ∪ E j)ᶜ) → Fin n → J j} {a₀ : Fin n}
    (hρ : IsScale ρ) (hn : 1 ≤ n) (hr : 0 < r) (hl : l ≤ r^2)
    (hd : Moderate ρ (fun j => (d j : ℝ))) (hPE : ∀ j, Disjoint (P j) (E j))
    (hb : ∀ j, (P j ∪ E j).card ≤ bound)
    (x : (j : ℕ) → CutTuple (Fin l) H n r (E j) (P j)) (hx : ∀ j, (x j).Valid real π)
    (ht : ∀ a i k, Moderate ρ (fun j => ‖(x j).T a i k‖))
    (hm : ∀ h a, Moderate ρ (fun j => ‖(x j).lam h a‖))
    (hq : ∀ h i k, Moderate ρ (fun j => ‖(x j).P h i k‖))
    (ha : ∀ h k, h ≠ k → ∃ a, Apart ρ (fun j => ‖(x j).lam h a - (x j).lam k a‖))
    (hC : Moderate ρ (fun j => frob (x j).C)) (hL : Moderate ρ (fun j => frob (x j).L))
    (hR : Moderate ρ R) (hη : Small ρ η)
    (h : ∀ j, SpanGroups (generatorColumns (A j)) (site j) ((P j ∪ E j)ᶜ)ᶜ
      (p j) (c j) (R j) (η j))
    (hs : ∀ j v, (site j v).card ≤ 1)
    (hv : ∀ j, SiteLabels (A j) (site j) (label j) a₀)
    (b : Fin (2*r^2))
    (hc : ∀ z i k, Small ρ (fun j => ‖A j (p j b z) i k - (x j).T z i k‖))
    (hreal : real → ∀ j i a z, (pivotCoeffs (label j) (c j) b i a z).im = 0)
    (hcut : ∀ j, Cutwise r (tensorModel (x j).C (x j).L (fun a =>
      (siteProduct (m := fun _ => n) (x j).T (hx j).commute
        ((hx j).normalizedLetter (pivotCoeffs (label j) (c j) b) a₀) a).val)) (ε j))
    (hε : Small ρ ε) :
    let W := fun j a => (siteProduct (m := fun _ => n) (x j).T (hx j).commute
      ((hx j).normalizedLetter (pivotCoeffs (label j) (c j) b) a₀) a).val
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ Y : (j : ℕ) → Arr ℂ (fun _ : Fin (d (φ j)) => n), (∀ j, AllCuts r (Y j)) ∧
        (real → ∀ j a, (Y j a).im = 0) ∧
        Small (ρ ∘ φ) (fun j => sqF (tensorModel (x (φ j)).C (x (φ j)).L (W (φ j)) - Y j)) := by
  intro W
  let g := fun j => pivotCoeffs (label j) (c j) b
  let B := fun j => (hx j).normalizedLetter (g j) a₀
  have hB := fun j => (hx j).normalizedLetter_eq (g j) a₀
  obtain ⟨k₁,k₂,k₀,u,v,e,f,hk₁,hk₂,hk₀,hg,_,hG,_,δ,hδ,hnear⟩ :=
    normalized_joint_readout (T := fun j => (x j).T) (lam := fun j => (x j).lam)
      (Q := fun j => (x j).P) (C := fun j => (x j).C) (L := fun j => (x j).L)
      hρ hr hl hd hPE hR hη h hs hv b (fun j => (hx j).commute)
      ht hc hq hm (fun j => (hx j).primary) B hB hC hL hcut hε
  exact final_repair (c := g) hρ hn hr hd hPE hb x hx ht hm hq ha hC hL
    (uniform_pivotCoeffs (label := label) hR h b) hreal a₀ B hB
    hk₁ hk₂ hk₀ u v e f hg hG hδ hnear

end SimApprox
end
end

module

public import SimApprox.Finish.RepairedProduct

/-! # Repairing the actual core equations and reconstructing the tensor -/

@[expose] public section
noncomputable section
namespace SimApprox
open Products Matrix

variable {κ H : Type} [Fintype κ] [Fintype H] [DecidableEq H] [Nonempty H]
  {real : Prop} {π : Equiv.Perm H} {n r s bound : ℕ} {d k l m : ℕ → ℕ} {ρ δ : ℕ → ℝ}
  {P E : (j : ℕ) → Finset (Fin (d j))}
  {c : (j : ℕ) → ↥((P j ∪ E j)ᶜ) → Fin n → κ → ℂ}

/-- Repair the tuple with coefficient C H and retain the original tensor
model with coefficient C as the target of the approximation. -/
theorem final_repair (hρ : IsScale ρ) (hn : 1 ≤ n) (hr : 0 < r)
    (hd : Moderate ρ (fun j => (d j : ℝ))) (hPE : ∀ j, Disjoint (P j) (E j))
    (hb : ∀ j, (P j ∪ E j).card ≤ bound)
    (x : (j : ℕ) → CutTuple κ H n r (E j) (P j)) (hx : ∀ j, (x j).Valid real π)
    (ht : ∀ z b t, Moderate ρ (fun j => ‖(x j).T z b t‖))
    (hl : ∀ h z, Moderate ρ (fun j => ‖(x j).lam h z‖))
    (hp : ∀ h b t, Moderate ρ (fun j => ‖(x j).P h b t‖))
    (ha : ∀ h k, h ≠ k → ∃ a, Apart ρ (fun j => ‖(x j).lam h a - (x j).lam k a‖))
    (hC : Moderate ρ (fun j => frob (x j).C)) (hL : Moderate ρ (fun j => frob (x j).L))
    (hc : ∀ a z, UniformModerate ρ (fun j i => ‖c j i a z‖))
    (hreal : real → ∀ j i a z, (c j i a z).im = 0) (a₀ : Fin n)
    (B : (j : ℕ) → ↥((P j ∪ E j)ᶜ) → Fin n → Algebra.adjoin ℂ (Set.range (x j).T))
    (hB : ∀ j i a, (normalizedSites (x j).T (x j).lam (x j).P (c j) a₀).B i a =
      (B j i a).val)
    (hk : ∀ j, k j ≤ s) (hl' : ∀ j, l j ≤ s) (hm : Moderate ρ (fun j => (m j : ℝ)))
    (u : (j : ℕ) → Fin (k j) → ↥((P j ∪ E j)ᶜ))
    (v : (j : ℕ) → Fin (l j) → ↥((P j ∪ E j)ᶜ))
    (e : (j : ℕ) → Fin (m j) → ↥((P j ∪ E j)ᶜ))
    (f : (j : ℕ) → (Fin (m j) → Fin n) → ℝ)
    (hg : ∀ j, (normalizedSites (x j).T (x j).lam (x j).P (c j) a₀).GoodJoint (e j) (f j))
    (hG : Moderate ρ (fun j => frob ((normalizedSites (x j).T (x j).lam (x j).P (c j) a₀).coreFactor
      a₀ (u j) (v j) (e j) (f j))))
    (hδ : Small ρ δ)
    (hnear : ∀ j, ∀ S ⊆ P j ∪ E j,
      ∃ M : Matrix (Coord (fun _ => n) S × Word κ (r^2))
        (Coord (fun _ => n) ((P j ∪ E j) \ S) × Word κ (r^2)) ℂ, M.rank ≤ r ∧
        ∀ b t, ‖coreMatrix (x j).T ((x j).C *
          (normalizedSites (x j).T (x j).lam (x j).P (c j) a₀).coreFactor
            a₀ (u j) (v j) (e j) (f j)) (x j).L S b t - M b t‖ ≤ δ j) :
    let A := fun j a => (siteProduct (m := fun _ => n) (x j).T (hx j).commute (B j) a).val
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ Y : (j : ℕ) → Arr ℂ (fun _ : Fin (d (φ j)) => n), (∀ j, AllCuts r (Y j)) ∧
        (real → ∀ j a, (Y j a).im = 0) ∧
        Small (ρ ∘ φ) (fun j => sqF (tensorModel (x (φ j)).C (x (φ j)).L (A (φ j)) - Y j)) := by
  intro A
  let F := fun j => normalizedSites (x j).T (x j).lam (x j).P (c j) a₀
  let G := fun j => (F j).coreFactor a₀ (u j) (v j) (e j) (f j)
  let z := fun j => (x j).withFactor (G j)
  have hz (j) : (z j).Valid real π :=
    (hx j).withFactor (G j) fun h => Sites.coreFactor_real
      ((hx j).normalized_real h (c j) (hreal h j) a₀).site _ _ _ _ _
  have hCG := SimApprox.moderate_frob_mul hρ (fun j => (x j).C) G hC hG
  obtain ⟨φ,hφ,y,hy,hrank,ht',hl₁,hp',he,hf⟩ :=
    CoreTuple.repair_cuts hρ hn hb z ht hl hp hCG hL hz ha hδ hnear
  refine ⟨φ,hφ,?_⟩
  exact reconstruct_after_repair
    (d := d ∘ φ) (P := fun j => P (φ j)) (E := fun j => E (φ j))
    (x := fun j => x (φ j)) (y := y) (c := fun j => c (φ j))
    (k := k ∘ φ) (l := l ∘ φ) (m := m ∘ φ)
    (hρ.subseq hφ) hr (hd.subseq hφ) (fun j => hPE (φ j)) (fun j => hx (φ j)) hy
    (hC.subseq hφ) (hL.subseq hφ) (fun a g => (hc a g).subseq hφ)
    (fun h j => hreal h (φ j)) ht' hl₁ hp' a₀ (fun j => B (φ j)) (fun j => hB (φ j))
    (fun j => hk (φ j)) (fun j => hl' (φ j)) (hm.subseq hφ)
    (fun j => u (φ j)) (fun j => v (φ j)) (fun j => e (φ j)) (fun j => f (φ j))
    (fun j => hg (φ j)) hrank he hf

end SimApprox
end
end

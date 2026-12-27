module

public import SimApprox.Core.Pad

/-! # Stabilizing the set of exceptional cut maps -/

@[expose] public section
noncomputable section
namespace SimApprox.CoreTuple
open Filter Products

variable {κ H : Type} [Fintype H] [DecidableEq H] [Finite κ]
    {real : Prop} {π : Equiv.Perm H} {ρ δ : ℕ → ℝ} {N r : ℕ}

/-- A single finite set of map pairs describes every cut along a subsequence. -/
theorem repair_patterns (hρ : IsScale ρ)
    (x : ℕ → CoreTuple κ H (Fin N) (Fin N) r) (A : ℕ → Set (Pattern N))
    (hx : ∀ s, Moderate ρ (fun j => ‖(x j).pack s‖))
    (hv : ∀ j, (x j).Valid real π)
    (ha : ∀ h k, h ≠ k → ∃ a, Apart ρ (fun j => ‖(x j).lam h a - (x j).lam k a‖))
    (hd : Small ρ δ) (hnear : ∀ j q, q ∈ A j → (x j).Approx q.1 q.2 (δ j)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (y : ℕ → CoreTuple κ H (Fin N) (Fin N) r),
      (∀ s, Perturbation (ρ ∘ φ) (fun j => (x (φ j)).pack s) (fun j => (y j).pack s)) ∧
      (∀ j, (y j).Valid real π) ∧ ∀ j q, q ∈ A (φ j) →
        (wordKernel (y j).T (y j).C (y j).L q.1 q.2).rank ≤ r := by
  classical
  obtain ⟨S,f,hf,hS⟩ := stabilize_finite A
  have ha' (h k) (he : h ≠ k) :
      ∃ a, Apart (ρ ∘ f) (fun j => ‖(x (f j)).lam h a - (x (f j)).lam k a‖) := by
    obtain ⟨a,h⟩ := ha h k he
    exact ⟨a,h.subseq hf⟩
  have hn (q : S) : ∃ B : ℕ → Matrix (Fin N × Word κ (r^2)) (Fin N × Word κ (r^2)) ℂ,
      (∀ j, (B j).rank ≤ r) ∧ ∀ u v, Small (ρ ∘ f) (fun j =>
        ‖wordKernel (x (f j)).T (x (f j)).C (x (f j)).L q.val.1 q.val.2 u v - B j u v‖) := by
    choose B hb he using fun j => hnear (f j) q.val (by rw [hS]; exact q.property)
    refine ⟨B,hb,fun u v => (hd.subseq hf).mono (Eventually.of_forall fun j => ?_)⟩
    rw [abs_norm]
    exact (he j u v).trans (le_abs_self _)
  obtain ⟨g,hg,y,hy,hv',_,hr⟩ := repair (hρ.subseq hf)
    (R := fun _ : S => Fin N) (D := fun _ : S => Fin N)
    (fun q : S => q.val.1) (fun q => q.val.2) (x ∘ f)
    (fun s => (hx s).subseq hf) (fun j => hv (f j)) ha' hn
  refine ⟨f ∘ g,hf.comp hg,y,hy,hv',?_⟩
  intro j q hq
  exact hr j ⟨q,(hS (g j)) ▸ (show q ∈ A (f (g j)) from hq)⟩

end SimApprox.CoreTuple
end
end

module

public import SimApprox.Finish.Fit

/-! # Choosing the commuting data on one subsequence -/

@[expose] public section
noncomputable section
namespace SimApprox
open Products Matrix Filter

variable {F : Type} [RCLike F] {n r l : ℕ} {d : ℕ → ℕ}
    {X : (j : ℕ) → Arr F (fun _ : Fin (d j) => n)} {a₀ : Fin n} {ρ : ℕ → ℝ}

theorem prepare_commuting (f : ScalarView F) (hρ : IsScale ρ) (hr : 0 < r)
    (w : (j : ℕ) → PivotStage (X j) a₀ r l) (b : Fin (2*r^2))
    (hm : ∀ a x y, Moderate ρ (fun j => ‖(w j).raw f b a x y‖))
    (hc : ∀ a u x y, Small ρ (fun j =>
      ‖((w j).raw f b a * (w j).raw f b u - (w j).raw f b u * (w j).raw f b a) x y‖)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (g : Fin r → Fin r)
      (T : ℕ → Fin l → Mat r) (lam : ℕ → PrimaryIndex g → Fin l → ℂ)
      (Q : ℕ → PrimaryIndex g → Mat r) (π : Equiv.Perm (PrimaryIndex g)),
      Nonempty (PrimaryIndex g) ∧
      (∀ a i k, Small (ρ ∘ φ) (fun j => ‖(w (φ j)).raw f b a i k - T j a i k‖)) ∧
      (∀ a i k, Moderate (ρ ∘ φ) (fun j => ‖T j a i k‖)) ∧
      (∀ h a, Moderate (ρ ∘ φ) (fun j => ‖lam j h a‖)) ∧
      (∀ h i k, Moderate (ρ ∘ φ) (fun j => ‖Q j h i k‖)) ∧
      (∀ h k, h ≠ k → ∃ a, Apart (ρ ∘ φ) (fun j => ‖lam j h a - lam j k a‖)) ∧
      ∀ j, ((w (φ j)).tuple f b (T j) (lam j) (Q j)).Valid f.real π := by
  let S : Set (Fin l) := {a : Fin l | f.real}
  have hs : ∀ a ∈ S, ∀ x y, Small ρ (fun j => ((w j).raw f b a x y).im) := by
    intro a h x y
    have hz j : ((w j).raw f b a x y).im = 0 := f.fixed h _
    simp only [hz]
    exact small_zero hρ
  obtain ⟨φ,hφ,T,g,lam,Q,π,hcard,hT,ht,hcomm,hreal,hl,ha,hq,hp,hpair⟩ :=
    repair_primary hρ hr (fun j => (w j).raw f b) S hm hc hs
  refine ⟨φ,hφ,g,T,lam,Q,π,Fintype.card_pos_iff.mp hcard.1,?_,ht,hl,hq,ha,?_⟩
  · intro a i k
    simpa only [norm_sub_rev] using hT a i k
  intro j
  apply (w (φ j)).tuple_valid f b hr (hcomm j) (hp j)
  intro h
  have hh := hpair (Set.eq_univ_iff_forall.mpr fun _ => h)
  exact ⟨fun a => hreal j a h,hh.2.1 j,hh.2.2 j⟩

/-- Descend from the complex model in the chosen axes to the original tensor. -/
theorem recover_model (f : ScalarView F) (hr : r ≤ n)
    (w : (j : ℕ) → PivotStage (X j) a₀ r l)
    (V : (j : ℕ) → Arr ℂ (fun _ : Fin (d j) => n))
    (hv : ∀ j, AllCuts r (V j)) (hf : f.real → ∀ j a, (V j a).im = 0)
    (he : Small ρ (fun j => sqF (f.map ∘ (w j).Y.changed - V j))) :
    ∃ Y : (j : ℕ) → Arr F (fun _ : Fin (d j) => n),
      (∀ j, AllCuts n (Y j)) ∧ Small ρ (fun j => sqF (X j - Y j)) := by
  choose U hu hU using fun j => f.descend (w j).Y.changed (V j) (hv j) (fun h => hf h j)
  choose Y hy hY using fun j => (w j).Y.recover (hu j) hr
  refine ⟨Y,hy,he.mono (Eventually.of_forall fun j => ?_)⟩
  rw [abs_of_nonneg (sqF_nonneg _)]
  exact ((hY j).trans_eq (hU j)).trans (le_abs_self _)

end SimApprox
end
end

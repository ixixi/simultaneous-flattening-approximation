module

public import SimApprox.Core.Labels

/-! # Simultaneous repair on the actual exceptional cuts -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Products Filter

variable {ρ : ℕ → ℝ}

theorem small_frob_fixed {I J : Type} [Fintype I] [Fintype J]
    (hρ : IsScale ρ) (M : ℕ → Matrix I J ℂ) (h : ∀ i k, Small ρ (fun j => ‖M j i k‖)) :
    Small ρ (fun j => frob (M j)) := by
  apply Small.sqrt _ hρ
  unfold matrixSqF
  refine small_finite_sum hρ fun i => small_finite_sum hρ fun k => ?_
  simp only [sq]
  exact (h i k).mul_moderate (h i k).moderate hρ

namespace CoreTuple
variable {κ H : Type} [Fintype H] [DecidableEq H] [Finite κ] {n r b : ℕ}
  {real : Prop} {π : Equiv.Perm H} {d : ℕ → ℕ} {δ : ℕ → ℝ}
  {E V : (j : ℕ) → Finset (Fin (d j))}

theorem repair_cuts (hρ : IsScale ρ) (hn : 1 ≤ n)
    (hc : ∀ j, (V j ∪ E j).card ≤ b) (x : (j : ℕ) → CutTuple κ H n r (E j) (V j))
    (ht : ∀ a i k, Moderate ρ (fun j => ‖(x j).T a i k‖))
    (hl : ∀ h a, Moderate ρ (fun j => ‖(x j).lam h a‖))
    (hp : ∀ h i k, Moderate ρ (fun j => ‖(x j).P h i k‖))
    (hC : Moderate ρ (fun j => frob (x j).C)) (hL : Moderate ρ (fun j => frob (x j).L))
    (hv : ∀ j, (x j).Valid real π)
    (ha : ∀ h k, h ≠ k → ∃ a, Apart ρ (fun j => ‖(x j).lam h a - (x j).lam k a‖))
    (hd : Small ρ δ)
    (hnear : ∀ j, ∀ S ⊆ V j ∪ E j, ∃ B : Matrix (Coord (fun _ => n) S × Word κ (r^2))
      (Coord (fun _ => n) ((V j ∪ E j) \ S) × Word κ (r^2)) ℂ, B.rank ≤ r ∧
      ∀ i k, ‖coreMatrix (x j).T (x j).C (x j).L S i k - B i k‖ ≤ δ j) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ)
        (y : (j : ℕ) → CutTuple κ H n r (E (φ j)) (V (φ j))),
      (∀ j, (y j).Valid real π) ∧
      (∀ j, ∀ S ⊆ V (φ j) ∪ E (φ j), (coreMatrix (y j).T (y j).C (y j).L S).rank ≤ r) ∧
      (∀ a i k, Perturbation (ρ ∘ φ) (fun j => (x (φ j)).T a i k) (fun j => (y j).T a i k)) ∧
      (∀ h a, Perturbation (ρ ∘ φ) (fun j => (x (φ j)).lam h a) (fun j => (y j).lam h a)) ∧
      (∀ h i k, Perturbation (ρ ∘ φ) (fun j => (x (φ j)).P h i k) (fun j => (y j).P h i k)) ∧
      Small (ρ ∘ φ) (fun j => frob ((x (φ j)).C - (y j).C)) ∧
      Small (ρ ∘ φ) (fun j => frob ((x (φ j)).L - (y j).L)) := by
  let z := fun j => padded hn (hc j) (x j)
  have hz : ∀ s, Moderate ρ (fun j => ‖(z j).pack s‖) := by
    refine moderate_pack (x := z) ht hl hp ?_ ?_
    · intro e i
      apply hC.mono hρ
      refine Eventually.of_forall fun j => ?_
      rw [abs_norm]
      exact (entry_le_frob (x j).C
        ((cutPadding hn (E j) ((Finset.card_le_card Finset.subset_union_right).trans
          (hc j))).get e) i).trans (le_abs_self _)
    · intro p i
      apply hL.mono hρ
      refine Eventually.of_forall fun j => ?_
      rw [abs_norm]
      exact (entry_le_frob (x j).L
        ((cutPadding hn (V j) ((Finset.card_le_card Finset.subset_union_left).trans
          (hc j))).get p) i).trans (le_abs_self _)
  obtain ⟨φ,hφ,y,hy,hyv,hr⟩ := repair_patterns hρ z (fun j => cuts hn (hc j)) hz
    (fun j => (hv j).rows _ _) ha hd (fun j => pad_cuts hn (hc j) _ (hnear j))
  refine ⟨φ,hφ,fun j => restored hn (hc (φ j)) (y j),fun j => (hyv j).rows _ _,
    fun j => restore_cuts hn (hc (φ j)) (y j) (hr j),
    fun a i k => hy (.inl (a,i,k)),fun h a => hy (.inr (.inl (h,a))),
    fun h i k => hy (.inr (.inr (.inl (h,i,k)))),?_,?_⟩
  · apply (small_frob_fixed (hρ.subseq hφ) (fun j => (z (φ j)).C - (y j).C)
      (fun i k => (hy (.inr (.inr (.inr (.inl (i,k)))))).small)).mono
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (frob_nonneg _),abs_of_nonneg (frob_nonneg _)]
    exact frob_unpad_le (cutPadding hn (E (φ j))
      ((Finset.card_le_card Finset.subset_union_right).trans (hc (φ j)))) _ _
  · apply (small_frob_fixed (hρ.subseq hφ) (fun j => (z (φ j)).L - (y j).L)
      (fun i k => (hy (.inr (.inr (.inr (.inr (i,k)))))).small)).mono
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (frob_nonneg _),abs_of_nonneg (frob_nonneg _)]
    exact frob_unpad_le (cutPadding hn (V (φ j))
      ((Finset.card_le_card Finset.subset_union_left).trans (hc (φ j)))) _ _

end CoreTuple
end SimApprox
end
end

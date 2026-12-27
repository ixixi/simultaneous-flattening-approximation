module

public import SimApprox.Entropy.Normalize
import Mathlib.Tactic.Tauto

/-! # Strong subadditivity for arbitrary cuts and the logarithmic test bound -/

@[expose] public section
noncomputable section
namespace SimApprox
open Finset Real

variable {d : ℕ} {F : Type} [RCLike F]

private def entropySplit (m : Fin d → ℕ) {U S T : Finset (Fin d)}
    (h : U = S ∪ T) (hd : Disjoint S T) : Coord m U ≃ Coord m S × Coord m T :=
  (coordCongr m h).trans (splitUnion m hd)

omit [RCLike F] in
private theorem match_flat {m : Fin d → ℕ} {I J : Type} (X : Arr F m) (S : Finset (Fin d))
    (e : Coord m S ≃ I) (f : Coord m Sᶜ ≃ J) (W : Matrix I J F)
    (h : ∀ a, W (e (split_equiv m S a).1) (f (split_equiv m S a).2) = X a) :
    (flat S X).submatrix e.symm f.symm = W := by
  ext i j
  obtain ⟨a,ha⟩ := ((split_equiv m S).trans (Equiv.prodCongr e f)).surjective (i,j)
  change (e (split_equiv m S a).1, f (split_equiv m S a).2) = (i,j) at ha
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
  rw [Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,flat_apply_split,h]

theorem cut_strong_subadditivity (F : Type) [RCLike F] : StrongSubadditivity F := by
  intro d R hR X hx A B
  let m := fun _ : Fin d => R
  let rA : Coord m A ≃ Coord m (A \ B) × Coord m (A ∩ B) := entropySplit m
    (by ext; simp only [mem_union,mem_inter,mem_sdiff]; tauto)
    (by simp only [disjoint_left,mem_inter,mem_sdiff]; tauto)
  let cA : Coord m Aᶜ ≃ Coord m (B \ A) × Coord m (A ∪ B)ᶜ := entropySplit m
    (by ext; simp only [mem_compl,mem_union,mem_sdiff]; tauto)
    (by simp only [disjoint_left,mem_compl,mem_union,mem_sdiff]; tauto)
  let rB : Coord m B ≃ Coord m (A ∩ B) × Coord m (B \ A) := entropySplit m
    (by ext; simp only [mem_union,mem_inter,mem_sdiff]; tauto)
    (by simp only [disjoint_left,mem_inter,mem_sdiff]; tauto)
  let cB : Coord m Bᶜ ≃ Coord m (A \ B) × Coord m (A ∪ B)ᶜ := entropySplit m
    (by ext; simp only [mem_compl,mem_union,mem_sdiff]; tauto)
    (by simp only [disjoint_left,mem_compl,mem_union,mem_sdiff]; tauto)
  let r₀ : Coord m (A ∪ B) ≃ Coord m (A \ B) × Coord m B := entropySplit m
    (by ext; simp only [mem_union,mem_sdiff]; tauto)
    (by simp only [disjoint_left,mem_sdiff]; tauto)
  let c₀ : Coord m (A ∩ B)ᶜ ≃ Coord m (A \ B) × Coord m Aᶜ := entropySplit m
    (by ext; simp only [mem_compl,mem_union,mem_inter,mem_sdiff]; tauto)
    (by simp only [disjoint_left,mem_compl,mem_sdiff]; tauto)
  let r := r₀.trans (Equiv.prodCongr (Equiv.refl _) rB)
  let c := c₀.trans (Equiv.prodCongr (Equiv.refl _) cA)
  let W := (flat (A ∪ B) X).submatrix r.symm (Equiv.refl _)
  have hw : ∀ a, W (r (split_equiv m (A ∪ B) a).1) (split_equiv m (A ∪ B) a).2 = X a := by
    intro a
    unfold W
    rw [Matrix.submatrix_apply,Equiv.symm_apply_apply,
      Equiv.refl_apply,flat_apply_split]
  have ha := match_flat X A rA cA (entropyAB W) hw
  have hb := match_flat X B rB cB (entropyBC W) hw
  have hi := match_flat X (A ∩ B) (Equiv.refl _) c (entropyB W) hw
  dsimp only
  rw [spectralEntropy_from_gram hR X hx (A ∪ B) r.symm (Equiv.refl _),
    spectralEntropy_from_gram hR X hx (A ∩ B) (Equiv.refl _).symm c.symm,
    spectralEntropy_from_gram hR X hx A rA.symm cA.symm,
    spectralEntropy_from_gram hR X hx B rB.symm cB.symm,ha,hb,hi,← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ hx.le
  exact (add_add_add_comm _ _ _ _).trans_le
    ((add_le_add (strong_subadditivity W) le_rfl).trans_eq (add_add_add_comm _ _ _ _))

/-- The same fixed list controls the maximum cut error over either field. -/
theorem logarithmic_tests (n : ℕ) (hn : 1 ≤ n) :
    ∃ (A : ℝ) (b : ℕ), 0 < A ∧ 0 < b ∧ ∀ d : ℕ, 2 ≤ d →
      ∃ C : Fin (testLength n d) → Finset (Fin d),
        (testLength n d : ℝ) ≤ A * log (2 * d) ∧ testCondition n (testTheta n) C ∧
        TestMax ℝ n b C ∧ TestMax ℂ n b C :=
  tests_of_entropy n hn (cut_strong_subadditivity ℝ) (cut_strong_subadditivity ℂ)

end SimApprox
end
end

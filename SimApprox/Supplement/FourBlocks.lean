module

public import SimApprox.Supplement.Cross
import Mathlib.Tactic.Tauto

/-! # The four coordinate blocks of two cuts (Supplement, Lemma S2.1)

A single permutation of the columns of the intersection cut separates
the other three blocks. The two crossed matrices then agree with the
original two flattenings up to row and column permutations.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Finset

variable {d : ℕ} {F : Type} [Field F]

private def splitBlocks (m : Fin d → ℕ) {U S T : Finset (Fin d)}
    (h : U = S ∪ T) (hd : Disjoint S T) : Coord m U ≃ Coord m S × Coord m T :=
  (coordCongr m h).trans (splitUnion m hd)

/-- The two ranks are preserved, using the same coordinate permutation
for both crossed matrices and for every array of the given format. -/
theorem four_blocks_eq (m : Fin d → ℕ) (A B : Finset (Fin d)) :
    ∃ e : Coord m (B \ A) × (Coord m (A \ B) × Coord m (A ∪ B)ᶜ) ≃ Coord m (A ∩ B)ᶜ,
      ∀ X : Arr F m,
        let M := (flat (A ∩ B) X).submatrix (Equiv.refl _) e
        (crossA M).rank = (flat A X).rank ∧ (crossB M).rank = (flat B X).rank := by
  let rA : Coord m A ≃ Coord m (A ∩ B) × Coord m (A \ B) := splitBlocks m
    (by ext; simp only [mem_union,mem_inter,mem_sdiff]; tauto)
    (by simp only [disjoint_left,mem_inter,mem_sdiff]; tauto)
  let cA : Coord m Aᶜ ≃ Coord m (B \ A) × Coord m (A ∪ B)ᶜ := splitBlocks m
    (by ext; simp only [mem_compl,mem_union,mem_sdiff]; tauto)
    (by simp only [disjoint_left,mem_compl,mem_union,mem_sdiff]; tauto)
  let rB : Coord m B ≃ Coord m (A ∩ B) × Coord m (B \ A) := splitBlocks m
    (by ext; simp only [mem_union,mem_inter,mem_sdiff]; tauto)
    (by simp only [disjoint_left,mem_inter,mem_sdiff]; tauto)
  let cB : Coord m Bᶜ ≃ Coord m (A \ B) × Coord m (A ∪ B)ᶜ := splitBlocks m
    (by ext; simp only [mem_compl,mem_union,mem_sdiff]; tauto)
    (by simp only [disjoint_left,mem_compl,mem_union,mem_sdiff]; tauto)
  let e₀ : Coord m (A ∩ B)ᶜ ≃ Coord m (B \ A) × Coord m Bᶜ := splitBlocks m
    (by ext; simp only [mem_compl,mem_union,mem_inter,mem_sdiff]; tauto)
    (by simp only [disjoint_left,mem_compl,mem_sdiff]; tauto)
  let e := e₀.trans (Equiv.prodCongr (Equiv.refl _) cB)
  refine ⟨e.symm,?_⟩
  intro X
  let M := (flat (A ∩ B) X).submatrix (Equiv.refl _) e.symm
  have ha : crossA M = (flat A X).submatrix rA.symm cA.symm := by
    ext p q
    obtain ⟨a,h⟩ := ((split_equiv m A).trans (Equiv.prodCongr rA cA)).surjective (p,q)
    change (rA (split_equiv m A a).1, cA (split_equiv m A a).2) = (p,q) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,flat_apply_split]
    change flat (A ∩ B) X (split_equiv m (A ∩ B) a).1
        (e.symm (e (split_equiv m (A ∩ B) a).2)) = X a
    rw [Equiv.symm_apply_apply,flat_apply_split]
  have hb : crossB M = (flat B X).submatrix rB.symm cB.symm := by
    ext p q
    obtain ⟨a,h⟩ := ((split_equiv m B).trans (Equiv.prodCongr rB cB)).surjective (p,q)
    change (rB (split_equiv m B a).1, cB (split_equiv m B a).2) = (p,q) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,flat_apply_split]
    change flat (A ∩ B) X (split_equiv m (A ∩ B) a).1
        (e.symm (e (split_equiv m (A ∩ B) a).2)) = X a
    rw [Equiv.symm_apply_apply,flat_apply_split]
  change (crossA M).rank = _ ∧ (crossB M).rank = _
  rw [ha,hb,Matrix.rank_submatrix,Matrix.rank_submatrix]
  exact ⟨rfl,rfl⟩

/-- Rank bounds for the two crossed flattenings in the intersection estimate. -/
theorem four_blocks (m : Fin d → ℕ) (A B : Finset (Fin d)) :
    ∃ e : Coord m (B \ A) × (Coord m (A \ B) × Coord m (A ∪ B)ᶜ) ≃ Coord m (A ∩ B)ᶜ,
      ∀ X : Arr F m,
        let M := (flat (A ∩ B) X).submatrix (Equiv.refl _) e
        (crossA M).rank ≤ (flat A X).rank ∧ (crossB M).rank ≤ (flat B X).rank := by
  obtain ⟨e,h⟩ := four_blocks_eq (F := F) m A B
  exact ⟨e,fun X => ⟨(h X).1.le,(h X).2.le⟩⟩

end SimApprox
end
end

module

public import SimApprox.Finish.Axes
public import SimApprox.Core.BlockReadout
import Mathlib.Tactic.Tauto

/-! # Original positions of regular and exceptional axes -/

@[expose] public section
noncomputable section
namespace SimApprox
open Finset

variable {d q g : ℕ} {P : Finset (Fin d)} (e : Fin q ≃ ↥Pᶜ)

def axisEmbedding : Fin q ↪ Fin d :=
  e.toEmbedding.trans (Function.Embedding.subtype _)

theorem disjoint_axis_map (D : Finset (Fin q)) :
    Disjoint P (D.map (axisEmbedding e)) := by
  rw [disjoint_left]
  intro i hi he
  obtain ⟨j,_,rfl⟩ := mem_map.mp he
  exact mem_compl.mp (e j).property hi

variable {E : Finset (Fin d)}

def regularPosition (i : ↥((P ∪ E)ᶜ)) : Fin q :=
  e.symm ⟨i.val,mem_compl.mpr fun h => mem_compl.mp i.property (mem_union_left _ h)⟩

theorem axisEmbedding_regular (i : ↥((P ∪ E)ᶜ)) :
    axisEmbedding e (regularPosition e i) = i.val :=
  congrArg Subtype.val (e.apply_symm_apply _)

theorem regularPosition_available {D : Finset (Fin q)}
    (i : ↥((P ∪ D.map (axisEmbedding e))ᶜ)) : regularPosition e i ∉ D := by
  intro h
  exact mem_compl.mp i.property (mem_union_right _ (mem_map.mpr
    ⟨_,h,axisEmbedding_regular e i⟩))

theorem split_remaining (h : Disjoint P E) : Pᶜ = (P ∪ E)ᶜ ∪ E := by
  ext i
  simp only [mem_union,mem_compl]
  have hi : i ∈ P → i ∈ E → False := fun hp he => disjoint_left.mp h hp he
  tauto

theorem regular_disjoint (P E : Finset (Fin d)) : Disjoint (P ∪ E)ᶜ E := by
  exact disjoint_left.mpr fun _ h h' => mem_compl.mp h (mem_union_right _ h')

variable (n : ℕ) (h : Disjoint P E) (s : Fin g ≃ ↥((P ∪ E)ᶜ))

def remainingOrder (n : ℕ) (h : Disjoint P E) (s : Fin g ≃ ↥((P ∪ E)ᶜ)) :
    ((Fin g → Fin n) × Coord (fun _ => n) E) ≃ FullIdx (fun _ : Fin q => n) :=
  ((complementCoordinates n e).trans ((coordCongr _ (split_remaining h)).trans
    ((splitUnion _ (regular_disjoint P E)).trans
      (Equiv.prodCongr (blockCoord n s) (Equiv.refl _))))).symm

include h in
theorem remainingOrder_restrict (x : FullIdx (fun _ : Fin d => n)) :
    remainingOrder e n h s (fun i => x (s i).val,fun i => x i.val) =
      fun i => x (e i).val := by
  apply (remainingOrder e n h s).symm.injective
  rw [Equiv.symm_apply_apply]
  have hh : complementCoordinates n e (fun i => x (e i).val) = fun i => x i.val := by
    funext i
    change x (e (e.symm i)).val = _
    rw [e.apply_symm_apply]
  simp only [remainingOrder,Equiv.symm_symm,Equiv.trans_apply,hh]
  rfl

include h in
theorem remainingOrder_update (a : Fin g → Fin n) (b : Coord (fun _ => n) E)
    (i : Fin g) (x : Fin n) :
    remainingOrder e n h s (Function.update a i x,b) =
      Function.update (remainingOrder e n h s (a,b)) (regularPosition e (s i)) x := by
  let p := remainingOrder e n h s
  apply p.symm.injective
  rw [show remainingOrder e n h s = p from rfl,Equiv.symm_apply_apply]
  have hh : p.symm (p (a,b)) = (a,b) := p.symm_apply_apply _
  have ha (j : Fin g) : p (a,b) (regularPosition e (s j)) = a j :=
    congrArg (fun t => t.1 j) hh
  have hb (j : E) : p (a,b) (e.symm ⟨j.val,mem_compl.mpr
      fun hj => disjoint_left.mp h hj j.property⟩) = b j := congrArg (fun t => t.2 j) hh
  apply Prod.ext
  · funext j
    change Function.update a i x j =
      Function.update (p (a,b)) (regularPosition e (s i)) x (regularPosition e (s j))
    by_cases hj : j = i
    · subst j; simp
    have hne : regularPosition e (s j) ≠ regularPosition e (s i) := fun he =>
      hj (s.injective (Subtype.ext ((axisEmbedding_regular e (s j)).symm.trans
        ((congrArg (axisEmbedding e) he).trans (axisEmbedding_regular e (s i))))))
    rw [Function.update_of_ne hj,Function.update_of_ne hne,ha]
  · funext j
    let k : ↥Pᶜ := ⟨j.val,mem_compl.mpr fun hj => disjoint_left.mp h hj j.property⟩
    change b j = Function.update (p (a,b)) (regularPosition e (s i)) x (e.symm k)
    have hne : e.symm k ≠ regularPosition e (s i) := by
      intro he
      have hj : j.val = (s i).val := congrArg Subtype.val (e.symm.injective he)
      exact mem_compl.mp (s i).property (mem_union_right _ (hj ▸ j.property))
    rw [Function.update_of_ne hne]
    exact (hb j).symm

end SimApprox
end
end

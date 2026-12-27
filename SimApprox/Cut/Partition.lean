module

public import SimApprox.Cut.SmallSide

/-! # A partition for the small-side argument in Proposition 2.2

Allocate floor(s/q) different axes to each block, and send the remaining
axes to the first block. The upper bound needed by the recurrence follows
from the presence of at least one other block of the guaranteed size. -/

@[expose] public section
namespace SimApprox
variable {d : ℕ}

/-- Both sides of each internal split are small, with no divisibility assumption. -/
theorem small_side_partition (S : Finset (Fin d)) (q : ℕ) (hq : 2 ≤ q) (hs : q ≤ S.card) :
    ∃ B : Fin q → Finset (Fin d),
      Finset.univ.biUnion B = S ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ∀ i, B i ⊆ S ∧ 0 < (B i).card ∧ S.card / q ≤ (B i).card ∧
        (B i).card ≤ S.card - S.card / q ∧
        (S \ B i).card ≤ S.card - S.card / q := by
  classical
  let b := S.card / q
  have hcard : Fintype.card (Fin q × Fin b) ≤ Fintype.card ↥S := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
    exact Nat.mul_div_le _ _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let a := fun p => (e p).val
  have ha : Function.Injective a := fun _ _ h => e.injective (Subtype.ext h)
  let f := Function.extend a Prod.fst (fun _ => (⟨0,by omega⟩ : Fin q))
  let B := fun i => S.filter fun x => f x = i
  have hsub (i : Fin q) : B i ⊆ S := Finset.filter_subset _ _
  have hd (i j : Fin q) (hne : i ≠ j) : Disjoint (B i) (B j) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  have hmin (i : Fin q) : b ≤ (B i).card := by
    let g : Fin b ↪ Fin d := ⟨fun y => a (i,y), fun _ _ h => congrArg Prod.snd (ha h)⟩
    have h : Finset.univ.map g ⊆ B i := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨(e (i,y)).property,ha.extend_apply _ _ (i,y)⟩
    simpa using Finset.card_le_card h
  refine ⟨B,?_,hd,?_⟩
  · ext x
    simp [B]
  intro i
  let j : Fin q := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have hji : j ≠ i := by
    intro he
    have hv := congrArg Fin.val he
    dsimp [j] at hv
    split at hv <;> simp at hv <;> omega
  have hrest : B j ⊆ S \ B i := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hsub j hx,Finset.disjoint_left.mp (hd j i hji) hx⟩
  have hj := (hmin j).trans (Finset.card_le_card hrest)
  have hi := hmin i
  have hle := Finset.card_le_card (hsub i)
  have he := Finset.card_sdiff_of_subset (hsub i)
  exact ⟨hsub i,lt_of_lt_of_le (Nat.div_pos hs (by omega)) hi,hi,by omega,by omega⟩

end SimApprox
end

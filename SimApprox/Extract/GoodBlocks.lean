module

public import SimApprox.Cut.UniformBlock

/-! # Uniform product contractions outside a small set of axes

A largest pairwise disjoint family of bad blocks has fewer than r members.
Its union meets every bad block and therefore accounts for at most
2(r-1) exceptional axes for singleton and two-axis tests.
-/

@[expose] public section
noncomputable section
namespace SimApprox

variable {F : Type} [RCLike F] {r n b d : ℕ} {m : Fin d → ℕ} {c : ℝ}

/-- A unit product contraction on S with squared lower bound c on W. -/
def GoodBlock (W : Submodule F (Arr F m)) (S : Finset (Fin d)) (c : ℝ) : Prop :=
  ∃ f : (i : S) → Fin (m i.val) → F,
    (∀ i, ∑ a, ‖f i a‖ ^ 2 = 1) ∧
    ∀ X ∈ W, c * sqF X ≤ ∑ v, ‖productContract S f X v‖ ^ 2

/-- Removing the union of a largest disjoint family of bad blocks leaves
only good blocks. The block size bound b is arbitrary. -/
theorem BlockLowerBound.good_blocks (h : BlockLowerBound F r b n c) (hm : ∀ i, m i ≤ n)
    (W : Submodule F (Arr F m)) (hW : Module.finrank F W = r) :
    ∃ E : Finset (Fin d), E.card ≤ b * (r-1) ∧
      ∀ S : Finset (Fin d), Disjoint S E → 1 ≤ S.card → S.card ≤ b → GoodBlock W S c := by
  classical
  let valid (D : Finset (Finset (Fin d))) :=
    (∀ S ∈ D, 1 ≤ S.card ∧ S.card ≤ b ∧ ¬ GoodBlock W S c) ∧
    ∀ S ∈ D, ∀ T ∈ D, S ≠ T → Disjoint S T
  let families := Finset.univ.filter valid
  have hne : families.Nonempty := ⟨∅, by simp [families, valid]⟩
  obtain ⟨D,hD,hmax⟩ := families.exists_max_image Finset.card hne
  obtain ⟨hbad,hdis⟩ := (Finset.mem_filter.mp hD).2
  have hlt : D.card < r := by
    by_contra! hr
    let e : Fin r → D := D.equivFin.symm ∘ Fin.castLE hr
    have he : Function.Injective e := D.equivFin.symm.injective.comp (Fin.castLE_injective hr)
    have hd : Pairwise fun i j => Disjoint (e i).val (e j).val := by
      intro i j hij
      exact hdis _ (e i).property _ (e j).property (fun heq => hij (he (Subtype.ext heq)))
    obtain ⟨i,hi⟩ := h d m (fun i => (e i).val) hd
      (fun i => (hbad _ (e i).property).2.1) (fun _ j _ => hm j) W hW
    exact (hbad _ (e i).property).2.2 hi
  refine ⟨D.biUnion id, ?_, ?_⟩
  · refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum (s := D) (fun S hS => (hbad S hS).2.1)).trans ?_
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right b (Nat.le_sub_one_of_lt hlt)
  intro S hd hs hb
  by_contra hS
  have hall (T) (hT : T ∈ D) : Disjoint S T :=
    hd.mono_right (Finset.subset_biUnion_of_mem id hT)
  have hn : S ∉ D := by
    intro hmem
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hs
    exact Finset.disjoint_left.mp (hall S hmem) hi hi
  have hvalid : valid (insert S D) := by
    constructor
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact ⟨hs,hb,hS⟩
      exact hbad T hT
    · intro T hT U hU ht
      rcases Finset.mem_insert.mp hT with rfl | hTD
      · rcases Finset.mem_insert.mp hU with rfl | hUD
        · exact (ht rfl).elim
        exact hall _ hUD
      rcases Finset.mem_insert.mp hU with rfl | hUD
      · exact (hall _ hTD).symm
      exact hdis _ hTD _ hUD ht
  have hle := hmax (insert S D) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvalid⟩)
  rw [Finset.card_insert_of_notMem hn] at hle
  exact (Nat.not_succ_le_self _) hle

/-- A common constant for all one- and two-axis contractions outside the
exceptional set. It is chosen before the ambient format and the subspace. -/
theorem good_blocks_field (F : Type) [RCLike F] (hr : 0 < r) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {d : ℕ} {m : Fin d → ℕ}, (∀ i, m i ≤ n) →
      ∀ W : Submodule F (Arr F m), Module.finrank F W = r →
        ∃ E : Finset (Fin d), E.card ≤ 2 * (r-1) ∧
          ∀ S : Finset (Fin d), Disjoint S E → 1 ≤ S.card → S.card ≤ 2 → GoodBlock W S c := by
  obtain ⟨c,hc,h⟩ := uniform_block_field F hr 2 n
  exact ⟨c,hc,fun hm W hW => h.good_blocks hm W hW⟩

/-- The same squared lower bound works over both the real and complex fields. -/
theorem good_blocks (hr : 0 < r) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      (∀ {d : ℕ} {m : Fin d → ℕ}, (∀ i, m i ≤ n) →
        ∀ W : Submodule ℝ (Arr ℝ m), Module.finrank ℝ W = r →
          ∃ E : Finset (Fin d), E.card ≤ 2 * (r-1) ∧
            ∀ S : Finset (Fin d), Disjoint S E → 1 ≤ S.card → S.card ≤ 2 → GoodBlock W S c) ∧
      (∀ {d : ℕ} {m : Fin d → ℕ}, (∀ i, m i ≤ n) →
        ∀ W : Submodule ℂ (Arr ℂ m), Module.finrank ℂ W = r →
          ∃ E : Finset (Fin d), E.card ≤ 2 * (r-1) ∧
            ∀ S : Finset (Fin d), Disjoint S E → 1 ≤ S.card → S.card ≤ 2 → GoodBlock W S c) := by
  obtain ⟨c,hc,hR,hC⟩ := uniform_block hr 2 n
  exact ⟨c,hc,fun hm W hW => hR.good_blocks hm W hW,fun hm W hW => hC.good_blocks hm W hW⟩

/-- One squared lower bound for both fields and all active ranks up to n.
Apply `BlockLowerBound.good_blocks` to either component to select the
exceptional axes after the active rank becomes known. -/
theorem uniform_pair_blocks (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 0 < r → r ≤ n →
      BlockLowerBound ℝ r 2 n c ∧ BlockLowerBound ℂ r 2 n c := by
  suffices h : ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 0 < r → r ≤ k →
      BlockLowerBound ℝ r 2 n c ∧ BlockLowerBound ℂ r 2 n c from h n
  intro k
  induction k with
  | zero => exact ⟨1,zero_lt_one,fun _ hr hk => (hr.not_ge hk).elim⟩
  | succ k ih =>
    obtain ⟨a,ha,h⟩ := ih
    obtain ⟨b,hb,hR,hC⟩ := uniform_block (Nat.succ_pos k) 2 n
    refine ⟨min a b,lt_min ha hb,?_⟩
    intro r hr hk
    rcases hk.eq_or_lt with rfl | hlt
    · exact ⟨hR.mono (min_le_right _ _), hC.mono (min_le_right _ _)⟩
    obtain ⟨hR',hC'⟩ := h r hr (Nat.le_of_lt_succ hlt)
    exact ⟨hR'.mono (min_le_left _ _), hC'.mono (min_le_left _ _)⟩

end SimApprox
end
end

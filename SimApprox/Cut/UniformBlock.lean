module

public import SimApprox.Cut.BlockCompression

/-! # Uniform disjoint block contractions

Pack the designated axes consecutively and replace the remaining axes by a
single factor. The resulting formats and block families form a finite set.
Take the minimum of their fixed-format constants, then the minimum over
the two scalar fields.
-/

@[expose] public section
noncomputable section
namespace SimApprox

variable {d q b M : ℕ} {m : Fin d → ℕ}

private theorem packed_axes (U : Finset (Fin d)) (k : ℕ) (hm : ∀ i ∈ U, m i ≤ M) :
    ∃ (r : Fin d → Fin (U.card + 1)) (n : Fin (U.card + 1) → ℕ),
      Set.InjOn r ↑U ∧ (∀ i ∈ U, m i = n (r i)) ∧
      Fintype.card (Coord n (U.image r)ᶜ) = k ∧ ∀ i, n i ≤ max M k := by
  let e := U.equivFin
  let r := fun i => if hi : i ∈ U then (e ⟨i, hi⟩).succ else 0
  let n : Fin (U.card + 1) → ℕ := Fin.cons k (fun i => m (e.symm i).val)
  have hr (i : Fin d) (hi : i ∈ U) : r i = (e ⟨i, hi⟩).succ := dite_eq_left hi
  refine ⟨r, n, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj h
    rw [hr i hi, hr j hj] at h
    exact congrArg Subtype.val (e.injective (Fin.succ_inj.mp h))
  · intro i hi
    rw [hr i hi]
    simp [n]
  · have he : (U.image r)ᶜ = {0} := by
      ext j
      rw [Finset.mem_compl, Finset.mem_singleton]
      cases j using Fin.cases with
      | zero =>
        refine iff_of_true ?_ rfl
        intro h
        obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
        exact Fin.succ_ne_zero _ ((hr i hi).symm.trans he)
      | succ j =>
        refine iff_of_false (not_not.mpr ?_) (Fin.succ_ne_zero _)
        exact Finset.mem_image.mpr ⟨(e.symm j).val, (e.symm j).property,
          (hr _ _).trans (congrArg Fin.succ (e.apply_symm_apply j))⟩
    rw [he, Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Finset.prod_coe_sort, Finset.prod_singleton]
    exact Fin.cons_zero _ _
  · intro i
    cases i using Fin.cases with
    | zero => simp [n]
    | succ i =>
      simpa [n] using (hm (e.symm i).val (e.symm i).property).trans (le_max_left M k)

private theorem uniform_bounded_formats (𝕂 : Type) [RCLike 𝕂] (hq : 0 < q) (D N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), d ≤ D → ∀ (m : Fin d → ℕ), (∀ i, m i ≤ N) →
      ∀ B : Fin q → Finset (Fin d), (Pairwise fun i j => Disjoint (B i) (B j)) →
      ∀ W : Submodule 𝕂 (Arr 𝕂 m), Module.finrank 𝕂 W = q →
      ∃ i, ∃ f : (j : B i) → Fin (m j.val) → 𝕂,
        (∀ j, ∑ x, ‖f j x‖ ^ 2 = 1) ∧
        ∀ X ∈ W, c * sqF X ≤ ∑ v, ‖productContract (B i) f X v‖ ^ 2 := by
  classical
  let F := Σ s : Fin (D + 1), (Fin s.val → Fin (N + 1)) × (Fin q → Finset (Fin s.val))
  let dims := fun (p : F) (i : Fin p.1.val) => (p.2.1 i).val
  let blocks := fun p : F => p.2.2
  have h (p : F) :
      ∃ c : ℝ, 0 < c ∧ ((Pairwise fun i j => Disjoint (blocks p i) (blocks p j)) →
        ∀ W : Submodule 𝕂 (Arr 𝕂 (dims p)), Module.finrank 𝕂 W = q →
        ∃ i, ∃ f : (j : blocks p i) → Fin (dims p j.val) → 𝕂,
          (∀ j, ∑ x, ‖f j x‖ ^ 2 = 1) ∧
          ∀ X ∈ W, c * sqF X ≤ ∑ v, ‖productContract (blocks p i) f X v‖ ^ 2) := by
    by_cases hp : Pairwise fun i j => Disjoint (blocks p i) (blocks p j)
    · obtain ⟨c, hc, hgood⟩ :=
        uniform_block_fixed 𝕂 (dims p) hq (blocks p) (Fintype.card_fin _).symm.le hp
      exact ⟨c, hc, fun _ => hgood⟩
    · exact ⟨1, zero_lt_one, fun h' => (hp h').elim⟩
  choose c hc hgood using h
  have hne : (Finset.univ : Finset F).Nonempty :=
    ⟨⟨0, fun _ => 0, fun _ => ∅⟩, Finset.mem_univ _⟩
  obtain ⟨p, _, hp⟩ := Finset.univ.exists_min_image c hne
  refine ⟨c p, hc p, ?_⟩
  intro d hd m hm B hB W hW
  let a : F := ⟨⟨d, Nat.lt_succ_of_le hd⟩, (fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩), B⟩
  obtain ⟨i, f, hf, hle⟩ := hgood a hB W hW
  exact ⟨i, f, hf, fun X hX => (mul_le_mul_of_nonneg_right (hp a (Finset.mem_univ _))
    (sqF_nonneg X)).trans (hle X hX)⟩

/-- A squared lower bound for some product contraction, uniform in the
ambient format. Only axes in the `q` designated blocks have dimension
bound `M`, and each of those blocks has at most `b` axes. -/
def BlockLowerBound (𝕂 : Type) [RCLike 𝕂] (q b M : ℕ) (c : ℝ) : Prop :=
  ∀ (d : ℕ) (m : Fin d → ℕ) (B : Fin q → Finset (Fin d)),
    (Pairwise fun i j => Disjoint (B i) (B j)) →
    (∀ i, (B i).card ≤ b) → (∀ i, ∀ j ∈ B i, m j ≤ M) →
    ∀ W : Submodule 𝕂 (Arr 𝕂 m), Module.finrank 𝕂 W = q →
      ∃ i, ∃ f : (j : B i) → Fin (m j.val) → 𝕂,
        (∀ j, ∑ x, ‖f j x‖ ^ 2 = 1) ∧
        ∀ X ∈ W, c * sqF X ≤ ∑ v, ‖productContract (B i) f X v‖ ^ 2

theorem BlockLowerBound.mono {𝕂 : Type} [RCLike 𝕂] {a c : ℝ}
    (h : BlockLowerBound 𝕂 q b M c) (hac : a ≤ c) : BlockLowerBound 𝕂 q b M a := by
  intro d m B hB hb hm W hW
  obtain ⟨i, f, hf, hle⟩ := h d m B hB hb hm W hW
  exact ⟨i, f, hf, fun X hX => (mul_le_mul_of_nonneg_right hac
    (sqF_nonneg X)).trans (hle X hX)⟩

/-- Uniform part of Lemma 2.1 for one scalar field, including `q = 1`. -/
theorem uniform_block_field (𝕂 : Type) [RCLike 𝕂] (hq : 0 < q) (b M : ℕ) :
    ∃ c : ℝ, 0 < c ∧ BlockLowerBound 𝕂 q b M c := by
  obtain ⟨c, hc, hgood⟩ := uniform_bounded_formats 𝕂 hq (q * b + 1)
    (max M ((M + 1) ^ (q * b) * q))
  refine ⟨c, hc, ?_⟩
  intro d m B hB hb hm W hW
  let U := Finset.univ.biUnion B
  have hU (i : Fin q) : B i ⊆ U := Finset.subset_biUnion_of_mem B (Finset.mem_univ i)
  have hd : U.card ≤ q * b := by
    refine Finset.card_biUnion_le.trans ?_
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i))
  have hM (j : Fin d) (hj : j ∈ U) : m j ≤ M := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
    exact hm i j hi
  have hN : Fintype.card (Coord m U) ≤ (M + 1) ^ (q * b) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Finset.prod_coe_sort]
    refine (Finset.prod_le_prod (fun i hi => (hM i hi).trans (Nat.le_succ _))).trans ?_
    rw [Finset.prod_const]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) hd
  obtain ⟨S, hk, hS⟩ := exists_slice_space W U
  rw [hW] at hk
  have hkb := hk.trans (Nat.mul_le_mul_right q hN)
  obtain ⟨r, n, hr, he, hk', hn⟩ := packed_axes U (Module.finrank 𝕂 S) hM
  apply transfer_block_lower W B hU r hr he S hS hk'
  rw [hW]
  apply hgood _ (Nat.succ_le_succ hd) n (fun j => (hn j).trans (max_le_max le_rfl hkb))
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro x hi hj
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨a', ha', heq⟩ := Finset.mem_image.mp hj
  exact Finset.disjoint_left.mp (hB hij) ha (hr (hU j ha') (hU i ha) heq ▸ ha')

/-- Lemma 2.1. The same positive constant works over both scalar fields.
The estimate is squared, so the lower bound for the least singular value
on the input subspace is `√c`. -/
theorem uniform_block (hq : 0 < q) (b M : ℕ) :
    ∃ c : ℝ, 0 < c ∧ BlockLowerBound ℝ q b M c ∧ BlockLowerBound ℂ q b M c := by
  obtain ⟨a, ha, hr⟩ := uniform_block_field ℝ hq b M
  obtain ⟨c, hc, hz⟩ := uniform_block_field ℂ hq b M
  exact ⟨min a c, lt_min ha hc, hr.mono (min_le_left _ _), hz.mono (min_le_right _ _)⟩

end SimApprox
end
end

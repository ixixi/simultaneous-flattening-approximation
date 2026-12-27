module

public import SimApprox.Cut.Reindex
public import Mathlib.Topology.Instances.Matrix

/-! # Injective product contractions on disjoint blocks

We separate the pivot rows of a subspace using at most one new axis per
additional row. This leaves a designated block disjoint from the separating
axes, including for a one-dimensional subspace.
-/

@[expose] public section
noncomputable section
namespace SimApprox

variable {d : ℕ} {m : Fin d → ℕ} {ι : Type*}

/-- Fewer than `D.card` axes suffice to distinguish the rows of a nonempty
set `D`. Adding a row creates at most one collision on the old axes. -/
theorem exists_separating_axes (D : Finset (FullIdx m)) (hD : D.Nonempty) :
    ∃ S : Finset (Fin d), S.card < D.card ∧
      ∀ a ∈ D, ∀ b ∈ D, (∀ i ∈ S, a i = b i) → a = b := by
  classical
  induction D using Finset.induction_on with
  | empty => simp at hD
  | @insert a D ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    by_cases h : D.Nonempty
    · obtain ⟨S, hc, hs⟩ := ih h
      suffices ∃ T : Finset (Fin d), T.card ≤ S.card + 1 ∧ S ⊆ T ∧
          ∀ b ∈ D, (∀ i ∈ T, a i = b i) → False by
        obtain ⟨T, ht, hst, hnew⟩ := this
        refine ⟨T, ht.trans_lt (Nat.succ_lt_succ hc), ?_⟩
        intro b hb' c hc' he
        rcases Finset.mem_insert.mp hb' with rfl | hb <;>
          rcases Finset.mem_insert.mp hc' with rfl | hc
        · rfl
        · exact (hnew c hc he).elim
        · exact (hnew b hb (fun i hi => (he i hi).symm)).elim
        · exact hs b hb c hc (fun i hi => he i (hst hi))
      by_cases hcol : ∃ b ∈ D, ∀ i ∈ S, a i = b i
      · obtain ⟨b, hb, hab⟩ := hcol
        obtain ⟨i, hi⟩ := Function.ne_iff.mp (show a ≠ b from fun e => ha (e.symm ▸ hb))
        refine ⟨insert i S, Finset.card_insert_le _ _, Finset.subset_insert _ _, ?_⟩
        intro c hc he
        have e : b = c := hs b hb c hc fun j hj =>
          (hab j hj).symm.trans (he j (Finset.mem_insert_of_mem hj))
        exact hi ((he _ (Finset.mem_insert_self ..)).trans (congrFun e.symm i))
      · exact ⟨S, Nat.le_succ _, le_rfl, fun b hb he => hcol ⟨b, hb, he⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅, by simp, by simp⟩

/-- Given at least as many pairwise disjoint blocks as distinct rows, some
block can be dropped while retaining distinct outside indices. -/
theorem exists_injective_projection [Fintype ι] (D : Finset (FullIdx m))
    (hD : D.Nonempty) (B : ι → Finset (Fin d)) (hcard : D.card ≤ Fintype.card ι)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∃ i, Set.InjOn (fun a => (split_equiv m (B i) a).2) (↑D : Set (FullIdx m)) := by
  obtain ⟨S, hc, hs⟩ := exists_separating_axes D hD
  have hex : ∃ i, Disjoint (B i) S := by
    by_contra! h
    choose f hf hg using fun i => Finset.not_disjoint_iff.mp (h i)
    have hi : Function.Injective (fun i => (⟨f i, hg i⟩ : S)) := by
      intro i j he
      by_contra hij
      have e : f i = f j := congrArg Subtype.val he
      exact Finset.disjoint_left.mp (hB hij) (hf i) (e.symm ▸ hf j)
    have hle := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_coe] at hle
    exact (hc.trans_le hcard).not_ge hle
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  intro a ha b hb he
  exact hs a ha b hb fun j hj => congrFun he
    ⟨j, Finset.mem_compl.mpr (Finset.disjoint_left.mp hi.symm hj)⟩

/-- Mixed radix weights assign every multi-index a distinct additive weight. -/
theorem exists_axis_weights (m : Fin d → ℕ) :
    ∃ w : (i : Fin d) → Fin (m i) → ℕ,
      Function.Injective (fun a : FullIdx m => ∑ i, w i (a i)) := by
  have aux (S : Finset (Fin d)) :
      ∃ w : (i : Fin d) → Fin (m i) → ℕ, ∀ a b : FullIdx m,
        (∑ i ∈ S, w i (a i)) = ∑ i ∈ S, w i (b i) → ∀ i ∈ S, a i = b i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ _ => 0, by simp⟩
    | @insert j S hj ih =>
      obtain ⟨w, hw⟩ := ih
      let v := fun (i : Fin d) (x : Fin (m i)) => if i = j then x.val else m j * w i x
      have hv (a : FullIdx m) :
          (∑ i ∈ insert j S, v i (a i)) = (a j).val + m j * ∑ i ∈ S, w i (a i) := by
        rw [Finset.sum_insert hj, Finset.mul_sum, show v j (a j) = (a j).val by simp [v]]
        congr 1
        exact Finset.sum_congr rfl fun i hi => ite_eq_right (show i ≠ j from fun e => hj (e ▸ hi))
      refine ⟨v, ?_⟩
      intro a b he
      rw [hv, hv] at he
      have he' := congrArg (· % m j) he
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a j).isLt,
        Nat.mod_eq_of_lt (b j).isLt] at he'
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Fin.ext he'
      · rw [he'] at he
        exact hw a b (Nat.mul_left_cancel (Nat.zero_lt_of_lt (a j).isLt)
          (Nat.add_left_cancel he)) i hi
  obtain ⟨w, hw⟩ := aux Finset.univ
  exact ⟨w, fun a b he => funext fun i => hw a b he i (Finset.mem_univ _)⟩

variable {𝕂 : Type}

section Pivots
variable [Field 𝕂]

/-- Choose as many pivot rows as the dimension of the subspace. Each comes
with a vector having pivot entry one and all lower-weight entries zero. -/
theorem exists_pivot_rows (W : Submodule 𝕂 (Arr 𝕂 m)) (wt : FullIdx m → ℕ) :
    ∃ D : Finset (FullIdx m), D.card = Module.finrank 𝕂 W ∧
      ∀ a ∈ D, ∃ X : W, X.val a = 1 ∧ ∀ b, X.val b ≠ 0 → wt a ≤ wt b := by
  classical
  let P : Finset (FullIdx m) := Finset.univ.filter fun a =>
    ∃ X : W, X.val a ≠ 0 ∧ ∀ b, X.val b ≠ 0 → wt a ≤ wt b
  let L : W →ₗ[𝕂] (P → 𝕂) :=
    LinearMap.pi fun a => (LinearMap.proj a.val).comp W.subtype
  have hL : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro X hX
    by_contra h
    have hne : X.val ≠ 0 := fun e => h (Subtype.ext e)
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
    let s := Finset.univ.filter fun b => X.val b ≠ 0
    obtain ⟨b, hb, hmin⟩ := s.exists_min_image wt
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    have hbn := (Finset.mem_filter.mp hb).2
    have hbp : b ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, X, hbn,
      fun c hc => hmin c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)⟩
    exact hbn (congrFun hX ⟨b, hbp⟩)
  have hle := LinearMap.finrank_le_finrank_of_injective hL
  rw [Module.finrank_pi, Fintype.card_coe] at hle
  obtain ⟨D, hD, hc⟩ := Finset.exists_subset_card_eq hle
  refine ⟨D, hc, ?_⟩
  intro a ha
  obtain ⟨X, hX, hmin⟩ := (Finset.mem_filter.mp (hD ha)).2
  refine ⟨(X.val a)⁻¹ • X, inv_mul_cancel₀ hX, ?_⟩
  intro b hb
  exact hmin b fun he => hb (by simp [he])

end Pivots

/-- Contract on `B` by a product of linear functionals. The coefficients
are those of the functionals themselves, so no conjugation is needed. -/
def productContract [CommSemiring 𝕂] (B : Finset (Fin d))
    (f : (i : B) → Fin (m i.val) → 𝕂) : Arr 𝕂 m →ₗ[𝕂] (Coord m Bᶜ → 𝕂) where
  toFun X v := ∑ u : Coord m B, (∏ i : B, f i (u i)) * flat B X u v
  map_add' X Y := by
    funext v
    simp [flat, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    funext v
    simp [flat, Finset.mul_sum, mul_left_comm]

theorem productContract_apply [CommSemiring 𝕂] (B : Finset (Fin d))
    (f : (i : B) → Fin (m i.val) → 𝕂) (X : Arr 𝕂 m) (v : Coord m Bᶜ) :
    productContract B f X v =
      ∑ u : Coord m B, (∏ i : B, f i (u i)) * X ((split_equiv m B).symm (u, v)) :=
  rfl

private theorem injective_of_det_ne_zero [Field 𝕂] {E : Type} [AddCommGroup E] [Module 𝕂 E]
    [FiniteDimensional 𝕂 E] {J : Type} [Fintype J] [DecidableEq J]
    (hcard : Fintype.card J = Module.finrank 𝕂 E) (L : E →ₗ[𝕂] (J → 𝕂)) (Y : J → E)
    (A : Matrix J J 𝕂) (hA : A.det ≠ 0) (hcol : ∀ i j, A i j = L (Y j) i) :
    Function.Injective L := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hcard.symm.trans (Module.finrank_pi 𝕂).symm)).mpr
  intro z
  obtain ⟨x, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)) z
  refine ⟨∑ j, x j • Y j, ?_⟩
  funext i
  simp [map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, hcol, mul_comm]

private theorem exists_good_parameter [NontriviallyNormedField 𝕂]
    {J : Type} [Fintype J] [DecidableEq J] (A : 𝕂 → Matrix J J 𝕂)
    (h0 : A 0 = 1) (hA : Continuous A) : ∃ t : 𝕂, t ≠ 0 ∧ (A t).det ≠ 0 := by
  have hd := hA.matrix_det.continuousAt (x := 0) |>.eventually_ne
    (show (A 0).det ≠ 0 by rw [h0, Matrix.det_one]; exact one_ne_zero)
  have hn : ∀ᶠ t : 𝕂 in nhdsWithin (0 : 𝕂) {0}ᶜ, t ≠ 0 := self_mem_nhdsWithin
  exact (hn.and (hd.filter_mono nhdsWithin_le_nhds)).exists

private theorem weight_split (B : Finset (Fin d)) (w : (i : Fin d) → Fin (m i) → ℕ)
    (u : Coord m B) (v : Coord m Bᶜ) :
    (∑ i, w i (((split_equiv m B).symm (u, v)) i)) =
      (∑ i : B, w i.val (u i)) + ∑ i : ↥(Bᶜ), w i.val (v i) := by
  suffices ∀ a : FullIdx m, (∑ i, w i (a i)) =
      (∑ i : B, w i.val (((split_equiv m B) a).1 i)) +
        ∑ i : ↥(Bᶜ), w i.val (((split_equiv m B) a).2 i) by
    simpa only [Equiv.apply_symm_apply] using this ((split_equiv m B).symm (u, v))
  intro a
  let g := fun i => w i (a i)
  exact (B.sum_add_sum_compl g).symm.trans (congrArg₂ (· + ·)
    (B.sum_coe_sort g).symm (Bᶜ.sum_coe_sort g).symm)

section Weighted

variable [NontriviallyNormedField 𝕂] (W : Submodule 𝕂 (Arr 𝕂 m))

/-- A projected pivot minor is nonsingular for some nonzero parameter.
Each column is divided by its pivot weight power and each row is multiplied
by the outside weight power. The rescaled matrix extends to the identity at
zero because the pivot has minimum weight on its column's support. -/
theorem exists_weighted_contraction (w : (i : Fin d) → Fin (m i) → ℕ)
    (hw : Function.Injective (fun a : FullIdx m => ∑ i, w i (a i)))
    (D : Finset (FullIdx m)) (hc : D.card = Module.finrank 𝕂 W)
    (hp : ∀ a ∈ D, ∃ X : W, X.val a = 1 ∧
      ∀ b, X.val b ≠ 0 → (∑ i, w i (a i)) ≤ ∑ i, w i (b i))
    (B : Finset (Fin d)) (hB : Set.InjOn (fun a => (split_equiv m B a).2) ↑D) :
    ∃ t : 𝕂, t ≠ 0 ∧ Set.InjOn
      (productContract B (fun i x => t ^ w i.val x)) (↑W : Set (Arr 𝕂 m)) := by
  classical
  let wt := fun a : FullIdx m => ∑ i, w i (a i)
  let v := fun a : D => (split_equiv m B a.val).2
  let row := fun (a : D) (u : Coord m B) => (split_equiv m B).symm (u, v a)
  choose X hx hmin using fun a : D => hp a.val a.property
  let A := fun t : 𝕂 => Matrix.of fun a b : D =>
    ∑ u, t ^ (wt (row a u) - wt b.val) * (X b).val (row a u)
  have h0 : A 0 = 1 := by
    have hoff (a b : D) (u : Coord m B) (h : row a u ≠ b.val) :
        (0 : 𝕂) ^ (wt (row a u) - wt b.val) * (X b).val (row a u) = 0 := by
      by_cases he : (X b).val (row a u) = 0
      · rw [he, mul_zero]
      have hlt : wt b.val < wt (row a u) :=
        lt_of_le_of_ne (hmin b _ he) fun e => h (hw e.symm)
      rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), zero_mul]
    apply Matrix.ext
    intro a b
    rw [Matrix.one_apply]
    change (∑ u, (0 : 𝕂) ^ (wt (row a u) - wt b.val) * (X b).val (row a u)) = _
    split
    · subst b
      let u := (split_equiv m B a.val).1
      have hu : row a u = a.val := (split_equiv m B).symm_apply_apply a.val
      rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _), hu, Nat.sub_self, pow_zero,
        one_mul, hx]
      intro u' _ hne
      exact hoff a a u' fun e => hne (congrArg Prod.fst
        ((split_equiv m B).symm.injective (e.trans hu.symm)))
    · rename_i hne
      apply Finset.sum_eq_zero
      intro u _
      apply hoff
      intro e
      apply hne
      apply Subtype.ext
      apply hB a.property b.property
      have he : (u, v a) = (split_equiv m B) b.val :=
        ((split_equiv m B).apply_symm_apply (u, v a)).symm.trans (congrArg _ e)
      change v a = _
      have hv := congrArg Prod.snd he
      exact hv
  have hA : Continuous A := by
    apply continuous_matrix
    intro a b
    exact continuous_finsetSum _ fun u _ => (continuous_id.pow _).mul continuous_const
  obtain ⟨t, ht, hdet⟩ := exists_good_parameter A h0 hA
  let C := productContract (m := m) B (fun i x => t ^ w i.val x)
  let out := fun a : D => ∑ i : ↥(Bᶜ), w i.val (v a i)
  let L : W →ₗ[𝕂] (D → 𝕂) := LinearMap.pi fun a =>
    (t ^ out a) • ((LinearMap.proj (v a)).comp (C.comp W.subtype))
  let Y := fun b : D => (t ^ wt b.val)⁻¹ • X b
  have hcol (a b : D) : A t a b = L (Y b) a := by
    change (∑ u, t ^ (wt (row a u) - wt b.val) * (X b).val (row a u)) =
      t ^ out a * C ((t ^ wt b.val)⁻¹ • (X b).val) (v a)
    rw [map_smul, Pi.smul_apply, smul_eq_mul, productContract_apply,
      Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    change _ = t ^ out a * ((t ^ wt b.val)⁻¹ *
      ((∏ i : B, t ^ w i.val (u i)) * (X b).val (row a u)))
    by_cases he : (X b).val (row a u) = 0
    · simp [he]
    have e : wt (row a u) = (∑ i : B, w i.val (u i)) + out a :=
      weight_split B w u (v a)
    have hle : wt b.val ≤ wt (row a u) := hmin b _ he
    rw [pow_sub₀ t ht hle, e, pow_add, Finset.prod_pow_eq_pow_sum]
    rw [mul_comm _ (t ^ out a), mul_assoc, mul_assoc,
      mul_left_comm _ ((t ^ wt b.val)⁻¹)]
  have hi := injective_of_det_ne_zero ((Fintype.card_coe D).trans hc) L Y (A t) hdet hcol
  refine ⟨t, ht, ?_⟩
  intro x hx y hy h
  apply congrArg Subtype.val (hi (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) ?_)
  funext a
  exact congrArg (fun z => t ^ out a * z) (congrFun h (v a))

end Weighted

section Unit

variable [RCLike 𝕂]

private theorem normalize_contract (B : Finset (Fin d))
    (f : (i : B) → Fin (m i.val) → 𝕂) (hf : ∀ i, ∃ x, f i x ≠ 0) :
    ∃ g : (i : B) → Fin (m i.val) → 𝕂, (∀ i, ∑ x, ‖g i x‖ ^ 2 = 1) ∧
      ∃ c : 𝕂, c ≠ 0 ∧ productContract B g = c • productContract B f := by
  let r := fun i => Real.sqrt (∑ x, ‖f i x‖ ^ 2)
  have hr (i : B) : 0 < r i := by
    obtain ⟨x, hx⟩ := hf i
    exact Real.sqrt_pos_of_pos (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨x, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hx) 2⟩)
  let s := fun i => (RCLike.ofReal (r i) : 𝕂)⁻¹
  refine ⟨fun i x => s i * f i x, ?_, ∏ i, s i, ?_, ?_⟩
  · intro i
    have he : r i ^ 2 = ∑ x, ‖f i x‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp only [norm_mul, mul_pow, ← Finset.mul_sum, s, norm_inv, RCLike.norm_ofReal,
      abs_of_pos (hr i), inv_pow, ← he, inv_mul_cancel₀ (pow_ne_zero _ (hr i).ne')]
  · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      inv_ne_zero (RCLike.ofReal_ne_zero.mpr (hr i).ne')
  · ext X v
    simp [productContract_apply, Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]

/-- Qualitative part of Lemma 2.1. A subspace of positive dimension at most
the number of designated blocks admits an injective contraction on one of
them by unit functionals, over either original scalar field. -/
theorem exists_injective_contraction [Fintype ι] (W : Submodule 𝕂 (Arr 𝕂 m))
    (hpos : 0 < Module.finrank 𝕂 W) (B : ι → Finset (Fin d))
    (hcard : Module.finrank 𝕂 W ≤ Fintype.card ι)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∃ i, ∃ f : (j : B i) → Fin (m j.val) → 𝕂,
      (∀ j, ∑ x, ‖f j x‖ ^ 2 = 1) ∧ Set.InjOn (productContract (B i) f) ↑W := by
  obtain ⟨w, hw⟩ := exists_axis_weights m
  obtain ⟨D, hc, hp⟩ := exists_pivot_rows W (fun a => ∑ i, w i (a i))
  have hD := Finset.card_pos.mp (hpos.trans_eq hc.symm)
  obtain ⟨i, hi⟩ := exists_injective_projection D hD B (hc.trans_le hcard) hB
  obtain ⟨t, ht, hinj⟩ := exists_weighted_contraction W w hw D hc hp (B i) hi
  obtain ⟨a, _⟩ := hD
  obtain ⟨g, hg, c, hne, he⟩ := normalize_contract (m := m) (B i)
    (fun j x => t ^ w j.val x) fun j => ⟨a j.val, pow_ne_zero _ ht⟩
  refine ⟨i, g, hg, ?_⟩
  rw [he]
  intro x hx y hy heq
  exact hinj hx hy (smul_right_injective _ hne heq)

end Unit

end SimApprox
end
end

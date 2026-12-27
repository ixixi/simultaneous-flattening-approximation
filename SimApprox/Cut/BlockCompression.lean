module

public import SimApprox.Cut.Uniform
public import SimApprox.Endpoints

/-! # Compressing the axes outside the designated blocks

Collect the slices of the input subspace on a union of designated axes.
An isometry on their span preserves both the input energy and the output
energy of every product contraction on a subset of that union.
-/

@[expose] public section
noncomputable section
namespace SimApprox

variable {d d' : ℕ} {m : Fin d → ℕ} {n : Fin d' → ℕ}
  {𝕂 : Type} [RCLike 𝕂] {U B : Finset (Fin d)}

/-- The slices on the designated axes span at most one copy of the input
space per designated multi-index. -/
theorem exists_slice_space (W : Submodule 𝕂 (Arr 𝕂 m)) (U : Finset (Fin d)) :
    ∃ S : Submodule 𝕂 (Coord m Uᶜ → 𝕂),
      Module.finrank 𝕂 S ≤ Fintype.card (Coord m U) * Module.finrank 𝕂 W ∧
      ∀ X ∈ W, ∀ u, flat U X u ∈ S := by
  classical
  let L : (Coord m U → W) →ₗ[𝕂] (Coord m Uᶜ → 𝕂) :=
    { toFun := fun f => ∑ u, flat U (f u).val u
      map_add' := by
        intro f g
        funext v
        simp [Finset.sum_apply, flat, Finset.sum_add_distrib]
      map_smul' := by
        intro c f
        funext v
        simp [Finset.sum_apply, flat, Finset.mul_sum] }
  refine ⟨L.range, ?_, ?_⟩
  · simpa [Module.finrank_pi_fintype] using L.finrank_range_le
  · intro X hX u
    refine ⟨Pi.single u (⟨X, hX⟩ : W), ?_⟩
    funext v
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
    rw [Fintype.sum_eq_single u, Pi.single_eq_same]
    intro a ha
    simp [Pi.single_eq_of_ne ha, flat]

/-- Isometrically encode a subspace by as many scalar coordinates as its
dimension. The linear extension off the subspace is arbitrary. -/
theorem exists_coordinate_isometry {I J : Type} [Fintype I] [Fintype J]
    (S : Submodule 𝕂 (I → 𝕂)) (hc : Fintype.card J = Module.finrank 𝕂 S) :
    ∃ T : (I → 𝕂) →ₗ[𝕂] (J → 𝕂),
      ∀ x ∈ S, (∑ j, ‖T x j‖ ^ 2) = ∑ i, ‖x i‖ ^ 2 := by
  let e₀ := (EuclideanSpace.equiv I 𝕂).symm.toLinearEquiv
  let E := S.map e₀.toLinearMap
  let e : S ≃ₗ[𝕂] E := e₀.submoduleMap S
  let b := ((stdOrthonormalBasis 𝕂 E).reindex
    (Fintype.equivFinOfCardEq (hc.trans e.finrank_eq)).symm).repr
  let L := (e.trans b.toLinearEquiv).trans (EuclideanSpace.equiv J 𝕂).toLinearEquiv
  obtain ⟨T, hT⟩ := LinearMap.exists_extend L.toLinearMap
  refine ⟨T, ?_⟩
  intro x hx
  have ht : T x = L ⟨x, hx⟩ := DFunLike.congr_fun hT ⟨x, hx⟩
  rw [ht]
  exact (EuclideanSpace.norm_sq_eq (b (e ⟨x, hx⟩))).symm.trans
    ((congrArg (· ^ 2) (b.norm_map (e ⟨x, hx⟩))).trans
      (EuclideanSpace.norm_sq_eq ((e ⟨x, hx⟩).val)))

private def joinBlock (u : Coord m B) (z : Coord m (U \ B)) : Coord m U :=
  fun i => if h : i.val ∈ B then u ⟨i.val, h⟩
    else z ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, h⟩⟩

private def splitOutside (m : Fin d → ℕ) (h : B ⊆ U) :
    Coord m Bᶜ ≃ Coord m (U \ B) × Coord m Uᶜ where
  toFun v := (fun i => v ⟨i.val, Finset.mem_compl.mpr (Finset.mem_sdiff.mp i.property).2⟩,
    fun i => v ⟨i.val, Finset.mem_compl.mpr (fun hb => Finset.mem_compl.mp i.property (h hb))⟩)
  invFun p i := if hu : i.val ∈ U then
    p.1 ⟨i.val, Finset.mem_sdiff.mpr ⟨hu, Finset.mem_compl.mp i.property⟩⟩
    else p.2 ⟨i.val, Finset.mem_compl.mpr hu⟩
  left_inv v := by
    funext i
    dsimp only
    split <;> rfl
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext i
      exact dite_eq_left (Finset.mem_sdiff.mp i.property).1
    · funext i
      exact dite_eq_right (Finset.mem_compl.mp i.property)

private theorem productContract_energy (h : B ⊆ U)
    (f : (j : B) → Fin (m j.val) → 𝕂) (X : Arr 𝕂 m) :
    (∑ v, ‖productContract B f X v‖ ^ 2) =
      ∑ z : Coord m (U \ B), ∑ y : Coord m Uᶜ,
        ‖(∑ u : Coord m B, (∏ j : B, f j (u j)) • flat U X (joinBlock u z)) y‖ ^ 2 := by
  rw [← (splitOutside m h).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  rw [productContract_apply, Finset.sum_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro u _
  rw [Pi.smul_apply, smul_eq_mul]
  congr 1
  apply congrArg X
  funext i
  by_cases hb : i ∈ B
  · simp [split_equiv, joinBlock, hb, h hb]
  · by_cases hu : i ∈ U <;> simp [split_equiv, splitOutside, joinBlock, hb, hu]

section Transfer

variable (r : Fin d → Fin d') (hr : Set.InjOn r ↑U) (hm : ∀ i ∈ U, m i = n (r i))

private def moveAxis {S : Finset (Fin d)} {S' : Finset (Fin d')}
    (hrS : Set.InjOn r ↑S) (he : S.image r = S') : S ≃ S' :=
  Equiv.ofBijective (fun i => ⟨r i.val, he ▸ Finset.mem_image_of_mem r i.property⟩)
    ⟨fun i j h => Subtype.ext (hrS i.property j.property (congrArg Subtype.val h)), by
      intro j
      obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp (show j.val ∈ S.image r by rw [he]; exact j.property)
      exact ⟨⟨i, hi⟩, Subtype.ext hij⟩⟩

private def moveCoord {S : Finset (Fin d)} {S' : Finset (Fin d')}
    (hrS : Set.InjOn r ↑S) (hmS : ∀ i ∈ S, m i = n (r i)) (he : S.image r = S') :
    Coord m S ≃ Coord n S' :=
  Equiv.piCongr (moveAxis r hrS he) fun i => finCongr (hmS i.val i.property)

private theorem moveCoord_apply {S : Finset (Fin d)} {S' : Finset (Fin d')}
    (hrS : Set.InjOn r ↑S) (hmS : ∀ i ∈ S, m i = n (r i)) (he : S.image r = S')
    (x : Coord m S) (i : S) :
    moveCoord r hrS hmS he x (moveAxis r hrS he i) = finCongr (hmS i.val i.property) (x i) :=
  Equiv.piCongr_apply_apply (moveAxis r hrS he) _ x i

include hr hm in
private theorem moveBlock (h : B ⊆ U)
    (g : (i : B.image r) → Fin (n i.val) → 𝕂) (hg : ∀ i, ∑ x, ‖g i x‖ ^ 2 = 1) :
    ∃ f : (i : B) → Fin (m i.val) → 𝕂, (∀ i, ∑ x, ‖f i x‖ ^ 2 = 1) ∧
      ∃ (e : Coord m B ≃ Coord n (B.image r))
        (p : Coord m (U \ B) ≃ Coord n (U.image r \ B.image r)),
        (∀ u, (∏ i, f i (u i)) = ∏ j, g j (e u j)) ∧
        ∀ u z, moveCoord r hr hm rfl (joinBlock u z) = joinBlock (e u) (p z) := by
  have hrB : Set.InjOn r ↑B := hr.mono h
  have hmB : ∀ i ∈ B, m i = n (r i) := fun i hi => hm i (h hi)
  have hrD : Set.InjOn r ↑(U \ B) := hr.mono (show ↑(U \ B) ⊆ (↑U : Set (Fin d)) from
    fun _ hi => (Finset.mem_sdiff.mp hi).1)
  have hmD : ∀ i ∈ U \ B, m i = n (r i) :=
    fun i hi => hm i (Finset.mem_sdiff.mp hi).1
  have hd : (U \ B).image r = U.image r \ B.image r := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hi, ?_⟩
      intro he
      obtain ⟨k, hk, he⟩ := Finset.mem_image.mp he
      exact hn (hr (h hk) hi he ▸ hk)
    · intro hj
      obtain ⟨hj, hn⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr
        ⟨hi, fun he => hn (Finset.mem_image_of_mem r he)⟩)
  let a := moveAxis r hrB rfl
  let f := fun (i : B) (x : Fin (m i.val)) => g (a i) (finCongr (hmB i.val i.property) x)
  refine ⟨f, ?_, moveCoord r hrB hmB rfl, moveCoord r hrD hmD hd, ?_, ?_⟩
  · intro i
    exact ((finCongr (hmB i.val i.property)).sum_comp
      (fun x => ‖g (a i) x‖ ^ 2)).trans (hg (a i))
  · intro u
    rw [← (moveAxis r hrB rfl).prod_comp]
    exact Finset.prod_congr rfl fun i _ => congrArg (g (a i))
      (moveCoord_apply r hrB hmB rfl u i).symm
  · intro u z
    funext j
    obtain ⟨i, rfl⟩ := (moveAxis r hr rfl).surjective j
    rw [moveCoord_apply]
    by_cases hi : i.val ∈ B
    · have hij : (moveAxis r hr rfl i).val ∈ B.image r := Finset.mem_image_of_mem r hi
      rw [joinBlock, dite_eq_left hi, joinBlock, dite_eq_left hij]
      exact (moveCoord_apply r hrB hmB rfl u ⟨i.val, hi⟩).symm
    · have hij : (moveAxis r hr rfl i).val ∉ B.image r := by
        intro hj
        obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hj
        exact hi (hr (h hk) i.property he ▸ hk)
      rw [joinBlock, dite_eq_right hi, joinBlock, dite_eq_right hij]
      exact (moveCoord_apply r hrD hmD hd z
        ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩).symm

end Transfer

variable {V : Finset (Fin d')}

private def transferSlices (e : Coord m U ≃ Coord n V)
    (T : (Coord m Uᶜ → 𝕂) →ₗ[𝕂] (Coord n Vᶜ → 𝕂)) :
    Arr 𝕂 m →ₗ[𝕂] Arr 𝕂 n where
  toFun X a := T (flat U X (e.symm (split_equiv n V a).1)) (split_equiv n V a).2
  map_add' X Y := by
    funext a
    have he (u : Coord m U) : flat U (X + Y) u = flat U X u + flat U Y u := rfl
    rw [he, map_add]
    rfl
  map_smul' c X := by
    funext a
    have he (u : Coord m U) : flat U (c • X) u = c • flat U X u := rfl
    rw [he, map_smul]
    rfl

private theorem flat_transferSlices (e : Coord m U ≃ Coord n V)
    (T : (Coord m Uᶜ → 𝕂) →ₗ[𝕂] (Coord n Vᶜ → 𝕂)) (X : Arr 𝕂 m) (u : Coord m U) :
    flat V (transferSlices e T X) (e u) = T (flat U X u) := by
  funext v
  change T (flat U X (e.symm ((split_equiv n V)
    ((split_equiv n V).symm (e u, v))).1)) ((split_equiv n V)
      ((split_equiv n V).symm (e u, v))).2 = _
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

variable {ι : Type*}

/-- Relabel the designated axes, and replace the remaining joint space by
a single space of dimension equal to the slice span. Every successful
lower bound in the new format transfers unchanged to the original one. -/
theorem transfer_block_lower (W : Submodule 𝕂 (Arr 𝕂 m)) (B : ι → Finset (Fin d))
    (hB : ∀ i, B i ⊆ U) (r : Fin d → Fin d') (hr : Set.InjOn r ↑U)
    (hm : ∀ i ∈ U, m i = n (r i))
    (S : Submodule 𝕂 (Coord m Uᶜ → 𝕂)) (hS : ∀ X ∈ W, ∀ u, flat U X u ∈ S)
    (hk : Fintype.card (Coord n (U.image r)ᶜ) = Module.finrank 𝕂 S)
    {c : ℝ}
    (h : ∀ P : Submodule 𝕂 (Arr 𝕂 n), Module.finrank 𝕂 P = Module.finrank 𝕂 W →
      ∃ i, ∃ g : (j : (B i).image r) → Fin (n j.val) → 𝕂,
        (∀ j, ∑ x, ‖g j x‖ ^ 2 = 1) ∧
        ∀ Y ∈ P, c * sqF Y ≤ ∑ v, ‖productContract ((B i).image r) g Y v‖ ^ 2) :
    ∃ i, ∃ f : (j : B i) → Fin (m j.val) → 𝕂,
      (∀ j, ∑ x, ‖f j x‖ ^ 2 = 1) ∧
      ∀ X ∈ W, c * sqF X ≤ ∑ v, ‖productContract (B i) f X v‖ ^ 2 := by
  obtain ⟨T, hT⟩ := exists_coordinate_isometry S hk
  let e := moveCoord r hr hm rfl
  let L := transferSlices e T
  have hnorm (X : Arr 𝕂 m) (hX : X ∈ W) : sqF (L X) = sqF X := by
    rw [sqF_eq_sum_flat (U.image r), sqF_eq_sum_flat U X, ← e.sum_comp]
    apply Finset.sum_congr rfl
    intro u _
    rw [show flat (U.image r) (L X) (e u) = _ from flat_transferSlices e T X u]
    exact hT _ (hS X hX u)
  have hi : Function.Injective (L.comp W.subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro X hX
    exact Subtype.ext ((sqF_eq_zero X.val).mp
      ((hnorm X.val X.property).symm.trans ((sqF_eq_zero _).mpr hX)))
  obtain ⟨i, g, hg, hgood⟩ := h _ (LinearMap.finrank_range_of_inj hi)
  obtain ⟨f, hf, a, p, hprod, hj⟩ := moveBlock r hr hm (hB i) g hg
  refine ⟨i, f, hf, ?_⟩
  intro X hX
  have hle := hgood (L X) ⟨⟨X, hX⟩, rfl⟩
  rw [hnorm X hX, productContract_energy (Finset.image_mono r (hB i))] at hle
  rw [productContract_energy (hB i)]
  refine hle.trans_eq ?_
  rw [← p.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  let s := ∑ u : Coord m (B i), (∏ j : B i, f j (u j)) • flat U X (joinBlock u z)
  have hs : s ∈ S := Submodule.sum_mem S fun u _ => Submodule.smul_mem S _ (hS X hX _)
  refine Eq.trans ?_ (hT s hs)
  have heq : (∑ v : Coord n ((B i).image r),
      (∏ j, g j (v j)) • flat (U.image r) (L X) (joinBlock v (p z))) = T s := by
    rw [← a.sum_comp, show T s = _ from map_sum T _ _]
    apply Finset.sum_congr rfl
    intro u _
    rw [map_smul, hprod, ← hj, show flat (U.image r) (L X) (e (joinBlock u z)) = _
      from flat_transferSlices e T X (joinBlock u z)]
  rw [heq]

end SimApprox
end
end

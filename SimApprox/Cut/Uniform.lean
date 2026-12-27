module

public import SimApprox.Cut.Contraction
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Lower bounds for product contractions

In a fixed format, use compactness of the unit sphere for the input of an
orthonormal frame, then compactness of the set of frames. Neither the
parameter set of contractions nor a singular value function needs a topology.
-/

@[expose] public section
noncomputable section
namespace SimApprox

private theorem uniform_pos_of_compact {X Y : Type} {J : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {s : Set X} {t : Set Y} (hs : IsCompact s) (ht : IsCompact t)
    (f : J → X × Y → ℝ) (hf : ∀ j, Continuous (f j))
    (h : ∀ x ∈ s, ∃ j, ∀ y ∈ t, 0 < f j (x, y)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ s, ∃ j, ∀ y ∈ t, c < f j (x, y) := by
  let U : Set (ℝ × X) := {p | ∃ j, ∀ y ∈ t, p.1 < f j (p.2, y)}
  have ho : IsOpen U := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro p ⟨j, hj⟩
    let V : Set ((ℝ × X) × Y) := {a | a.1.1 < f j (a.1.2, a.2)}
    have hv : IsOpen V := isOpen_lt continuous_fst.fst
      ((hf j).comp (continuous_fst.snd.prodMk continuous_snd))
    have hpt : {p} ×ˢ t ⊆ V := by
      rintro ⟨q, y⟩ ⟨rfl : q = p, hy⟩
      exact hj y hy
    obtain ⟨u, _, hu, _, hp, hsub, hprod⟩ :=
      generalized_tube_lemma isCompact_singleton ht hv hpt
    exact ⟨u, fun q hq => ⟨j, fun y hy => hprod (show (q, y) ∈ _ from ⟨hq, hsub hy⟩)⟩,
      hu, Set.singleton_subset_iff.mp hp⟩
  have h0 : {(0 : ℝ)} ×ˢ s ⊆ U := by
    rintro ⟨c, x⟩ ⟨hc, hx⟩
    obtain rfl : c = 0 := hc
    exact h x hx
  obtain ⟨u, _, hu, _, hzero, hsub, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton hs ho h0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu 0 (Set.singleton_subset_iff.mp hzero)
  obtain ⟨c, hc, hce⟩ := exists_between hε
  have hcu := hball (show c ∈ Metric.ball (0 : ℝ) ε by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc])
  exact ⟨c, hc, fun x hx => hprod (show (c, x) ∈ _ from ⟨hcu, hsub hx⟩)⟩

variable {𝕂 : Type} [RCLike 𝕂] {q : ℕ}

section Frames

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕂 E] [FiniteDimensional 𝕂 E]

private theorem isCompact_frames :
    IsCompact {T : EuclideanSpace 𝕂 (Fin q) →L[𝕂] E | ∀ x, ‖T x‖ = ‖x‖} := by
  let := FiniteDimensional.proper 𝕂 (EuclideanSpace 𝕂 (Fin q) →L[𝕂] E)
  apply (isCompact_closedBall 0 1).of_isClosed_subset
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq
      (continuous_id.clm_apply continuous_const).norm continuous_const
  · intro T hT
    rw [Metric.mem_closedBall, dist_zero_right]
    exact T.opNorm_le_bound zero_le_one fun x => by rw [hT x, one_mul]

/-- A family of continuous quadratics that is positive definite one member
at a time on every `q`-plane has a positive lower bound uniform over planes. -/
private theorem uniform_lower_of_injective {J : Type*} (f : J → E → ℝ)
    (hf : ∀ j, Continuous (f j)) (hsmul : ∀ j (t : 𝕂) x, f j (t • x) = ‖t‖ ^ 2 * f j x)
    (h : ∀ W : Submodule 𝕂 E, Module.finrank 𝕂 W = q →
      ∃ j, ∀ x ∈ W, x ≠ 0 → 0 < f j x) :
    ∃ c : ℝ, 0 < c ∧ ∀ W : Submodule 𝕂 E, Module.finrank 𝕂 W = q →
      ∃ j, ∀ x ∈ W, c * ‖x‖ ^ 2 ≤ f j x := by
  let F := EuclideanSpace 𝕂 (Fin q)
  let g := fun j (p : (F →L[𝕂] E) × F) => f j (p.1 p.2)
  have hg : ∀ j, Continuous (g j) := fun j =>
    (hf j).comp (continuous_fst.clm_apply continuous_snd)
  have hp (T : F →L[𝕂] E) (hT : ∀ x, ‖T x‖ = ‖x‖) :
      ∃ j, ∀ z ∈ Metric.sphere (0 : F) 1, 0 < g j (T, z) := by
    have hi : Function.Injective T.toLinearMap := by
      apply (injective_iff_map_eq_zero _).mpr
      intro z hz
      exact norm_eq_zero.mp ((hT z).symm.trans ((congrArg norm hz).trans norm_zero))
    have hd : Module.finrank 𝕂 (LinearMap.range T.toLinearMap) = q :=
      (LinearMap.finrank_range_of_inj hi).trans (finrank_euclideanSpace.trans (Fintype.card_fin _))
    obtain ⟨j, hj⟩ := h _ hd
    refine ⟨j, ?_⟩
    intro z hz
    apply hj _ (LinearMap.mem_range.mpr ⟨z, rfl⟩)
    intro he
    rw [Metric.mem_sphere, dist_zero_right, ← hT z, show T z = 0 from he, norm_zero] at hz
    exact zero_ne_one hz
  obtain ⟨c, hc, hgood⟩ := uniform_pos_of_compact isCompact_frames
    (isCompact_sphere (0 : F) 1) g hg hp
  refine ⟨c, hc, ?_⟩
  intro W hW
  let e := ((stdOrthonormalBasis 𝕂 W).reindex (finCongr hW)).repr
  let T : F →L[𝕂] E := (W.subtypeₗᵢ.comp e.symm.toLinearIsometry).toContinuousLinearMap
  obtain ⟨j, hj⟩ := hgood T (fun z => e.symm.norm_map z)
  refine ⟨j, ?_⟩
  intro x hx
  by_cases hzero : x = 0
  · have h0 := hsmul j 0 (0 : E)
    simp only [zero_smul, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at h0
    simp [hzero, h0]
  let z := e ⟨x, hx⟩
  have he : T z = x := congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  have hn : ‖z‖ = ‖x‖ := e.norm_map ⟨x, hx⟩
  have hnz : z ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne (norm_ne_zero_iff.mpr hzero))
  have hz : (RCLike.ofReal ‖z‖ : 𝕂)⁻¹ • z ∈ Metric.sphere (0 : F) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul_inv_norm hnz]
  have hb := (hj _ hz).le
  change c ≤ f j (T _) at hb
  rw [map_smul, he, hsmul, hn, norm_inv, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg x), inv_pow, le_inv_mul_iff₀ (sq_pos_of_pos
      (norm_pos_iff.mpr hzero)), mul_comm _ c] at hb
  exact hb

end Frames

/-- Uniformize injectivity for a family of coordinate maps in one fixed
ambient dimension. The index set of candidate maps can be infinite. -/
theorem uniform_coordinate_lower {I : Type} [Fintype I] {J : Type*}
    {K : J → Type} [∀ j, Fintype (K j)]
    (L : (j : J) → (I → 𝕂) →ₗ[𝕂] (K j → 𝕂))
    (h : ∀ W : Submodule 𝕂 (I → 𝕂), Module.finrank 𝕂 W = q →
      ∃ j, Set.InjOn (L j) ↑W) :
    ∃ c : ℝ, 0 < c ∧ ∀ W : Submodule 𝕂 (I → 𝕂), Module.finrank 𝕂 W = q →
      ∃ j, ∀ x ∈ W, c * (∑ a, ‖x a‖ ^ 2) ≤ ∑ b, ‖L j x b‖ ^ 2 := by
  let e := (EuclideanSpace.equiv I 𝕂).toLinearEquiv
  let f := fun j (y : EuclideanSpace 𝕂 I) => ∑ b, ‖L j (e y) b‖ ^ 2
  have hf (j : J) : Continuous (f j) := by
    apply continuous_finsetSum
    intro b _
    exact ((continuous_apply b).comp ((L j).continuous_of_finiteDimensional.comp
      (EuclideanSpace.equiv I 𝕂).continuous)).norm.pow _
  have hs (j : J) (t : 𝕂) (x : EuclideanSpace 𝕂 I) :
      f j (t • x) = ‖t‖ ^ 2 * f j x := by
    simp [f, norm_mul, mul_pow, Finset.mul_sum]
  have hp (W : Submodule 𝕂 (EuclideanSpace 𝕂 I)) (hW : Module.finrank 𝕂 W = q) :
      ∃ j, ∀ x ∈ W, x ≠ 0 → 0 < f j x := by
    obtain ⟨j, hj⟩ := h _ ((e.submoduleMap W).finrank_eq.symm.trans hW)
    refine ⟨j, ?_⟩
    intro x hx hne
    have hn : L j (e x) ≠ 0 := by
      intro he
      apply e.map_ne_zero_iff.mpr hne
      exact hj (Submodule.mem_map.mpr ⟨x, hx, rfl⟩) (Submodule.zero_mem _)
        (he.trans (map_zero (L j)).symm)
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hn
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨b, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hb)⟩
  obtain ⟨c, hc, hgood⟩ := uniform_lower_of_injective f hf hs hp
  refine ⟨c, hc, ?_⟩
  intro W hW
  obtain ⟨j, hj⟩ := hgood _ ((e.symm.submoduleMap W).finrank_eq.symm.trans hW)
  refine ⟨j, ?_⟩
  intro x hx
  have hb := hj (e.symm x) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
  unfold f at hb
  rw [EuclideanSpace.norm_sq_eq, e.apply_symm_apply] at hb
  exact hb

variable {d : ℕ} {m : Fin d → ℕ} {ι : Type*} [Fintype ι]

/-- Squared lower bound uniform over all subspaces of the given dimension
for one fixed format and family of designated blocks. -/
theorem uniform_block_fixed (𝕂 : Type) [RCLike 𝕂] (m : Fin d → ℕ) (hq : 0 < q)
    (B : ι → Finset (Fin d)) (hcard : q ≤ Fintype.card ι)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∃ c : ℝ, 0 < c ∧ ∀ W : Submodule 𝕂 (Arr 𝕂 m), Module.finrank 𝕂 W = q →
      ∃ i, ∃ f : (j : B i) → Fin (m j.val) → 𝕂,
        (∀ j, ∑ x, ‖f j x‖ ^ 2 = 1) ∧
        ∀ X ∈ W, c * sqF X ≤ ∑ v, ‖productContract (B i) f X v‖ ^ 2 := by
  let J := Σ i, {f : (j : B i) → Fin (m j.val) → 𝕂 // ∀ j, ∑ x, ‖f j x‖ ^ 2 = 1}
  let L := fun j : J => productContract (m := m) (B j.1) j.2.val
  have h (W : Submodule 𝕂 (Arr 𝕂 m)) (hW : Module.finrank 𝕂 W = q) :
      ∃ j : J, Set.InjOn (L j) ↑W := by
    obtain ⟨i, f, hf, hi⟩ :=
      exists_injective_contraction W (hq.trans_eq hW.symm) B (hW.trans_le hcard) hB
    exact ⟨⟨i, f, hf⟩, hi⟩
  obtain ⟨c, hc, hgood⟩ := uniform_coordinate_lower L h
  refine ⟨c, hc, ?_⟩
  intro W hW
  obtain ⟨j, hj⟩ := hgood W hW
  exact ⟨j.1, j.2.val, j.2.property, hj⟩

end SimApprox
end
end

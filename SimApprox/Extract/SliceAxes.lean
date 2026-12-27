module

public import SimApprox.Extract.GoodBlocks
public import SimApprox.Extract.ReadSlices
public import SimApprox.Extract.Reference

/-! # Product coordinates adapted to a family of slices

Choose the first row at each good site to be a good contraction.
The output coordinates on the remaining sites change by an isometry.
A good contraction on a pair can be carried to the new coordinates
by a transpose inverse. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {I J F : Type} [RCLike F] {d n r : ℕ} {m : Fin d → ℕ} {γ c : ℝ}

/-- A lower bound on the squared norm of every unit direction. -/
def SliceLower [Fintype I] (U : Matrix I (Fin r) F) (δ : ℝ) : Prop :=
  ∀ x : Fin r → F, (∑ i, ‖x i‖ ^ 2) = 1 → δ ≤ ∑ i, ‖U.mulVec x i‖ ^ 2

/-- Restrict a matrix with a tensor row index to one coordinate at one site. -/
def siteSlice (U : Matrix (FullIdx m) J F) (i : Fin d) (a : Fin (m i)) :
    Matrix (Coord m {i}ᶜ) J F :=
  (moveBlock {i} U).submatrix id (fun j => (j, (singletonCoord m i).symm a))

private theorem exists_first_row (a₀ : Fin n) (f : Fin n → F) (hf : ∑ a, ‖f a‖ ^ 2 = 1) :
    ∃ D : Matrix (Fin n) (Fin n) F, Dᴴ * D = 1 ∧ ∀ a, D a₀ a = f a := by
  let x : EuclideanSpace F (Fin n) := WithLp.toLp 2 (star f)
  have hx : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x, hf]
  let s : Set (Fin n) := {a₀}
  let g : Fin n → EuclideanSpace F (Fin n) := fun _ => x
  have horth : Orthonormal F (s.domRestrict g) := orthonormal_subsingleton_iff.mpr fun _ => hx
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let Q := Matrix.of fun (i j : Fin n) => b j i
  have hQ : Qᴴ * Q = 1 := by
    ext i j
    rw [Matrix.one_apply, ← orthonormal_iff_ite.mp b.orthonormal i j,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  refine ⟨Qᴴ, by rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hQ, ?_⟩
  intro a
  simp only [Matrix.conjTranspose_apply, Q, Matrix.of_apply, hb a₀ (Set.mem_singleton _)]
  exact star_star _

private theorem block_frame (D : ∀ i, Matrix (Fin (m i)) (Fin (m i)) F)
    (hd : ∀ i, (D i)ᴴ * D i = 1) (S : Finset (Fin d)) :
    (blockMap D S)ᴴ * blockMap D S = 1 := by
  calc
    _ = blockMap (fun i => (D i)ᴴ * D i) S := by
      ext u v
      simp only [blockMap, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_prod, Fintype.prod_sum, Finset.prod_mul_distrib]
    _ = 1 := blockMap_identity _ S (fun i _ => hd i)

private theorem vector_frame [Fintype I] [DecidableEq I] (A : Matrix I I F)
    (ha : Aᴴ * A = 1) (x : I → F) :
    ∑ i, ‖A.mulVec x i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  have h := matrixSqF_frame A ha (Matrix.replicateCol Unit x)
  rw [← Matrix.replicateCol_mulVec] at h
  simpa [matrixSqF] using h

private theorem contract_vec (U : Matrix (FullIdx m) (Fin r) F) (S : Finset (Fin d))
    (f : Coord m S → F) (x : Fin r → F) :
    (contractColumn f (moveBlock S U)).mulVec x = (flat S (U.mulVec x))ᵀ.mulVec f := by
  funext w
  simp only [Matrix.mulVec, dotProduct, contractColumn, moveBlock, Matrix.of_apply,
    Matrix.transpose_apply, flat, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, mul_comm (f a)]
  rfl

private theorem contract_change (U : Matrix (FullIdx m) (Fin r) F)
    (D : ∀ i, Matrix (Fin (m i)) (Fin (m i)) F) (hd : ∀ i, (D i)ᴴ * D i = 1)
    (S : Finset (Fin d)) (f g : Coord m S → F) (hg : (blockMap D S)ᵀ.mulVec g = f)
    (h : SliceLower (contractColumn f (moveBlock S U)) γ) :
    SliceLower (contractColumn g (moveBlock S (rowMap D * U))) γ := by
  intro x hx
  have hx' : (rowMap D * U).mulVec x = mapAxes D (U.mulVec x) := by
    rw [← Matrix.mulVec_mulVec]
    rfl
  have hl := h x hx
  rw [contract_vec] at hl
  rw [contract_vec, hx', flat_mapAxes, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg,
    vector_frame _ (block_frame D hd Sᶜ)]
  exact hl

private theorem contract_lower (U : Matrix (FullIdx m) (Fin r) F)
    (hu : SliceLower U γ) (hc : 0 < c)
    (S : Finset (Fin d)) (h : GoodBlock U.mulVecLin.range S c) :
    ∃ f : Coord m S → F, (∑ a, ‖f a‖ ^ 2) = 1 ∧
      SliceLower (contractColumn f (moveBlock S U)) (c * γ) := by
  obtain ⟨g, hg, hlow⟩ := h
  let f := fun a : Coord m S => ∏ i : S, g i (a i)
  refine ⟨f, ?_, ?_⟩
  · simp only [f, norm_prod, ← Finset.prod_pow]
    exact (Fintype.prod_sum (fun i a => ‖g i a‖ ^ 2)).symm.trans (by simp [hg])
  intro x hx
  have he := hlow (U.mulVec x) ⟨x, rfl⟩
  refine (mul_le_mul_of_nonneg_left (hu x hx) hc.le).trans (he.trans_eq ?_)
  rw [contract_vec]
  refine Finset.sum_congr rfl fun v _ => ?_
  change ‖∑ a, f a * flat S (U.mulVec x) a v‖ ^ 2 =
    ‖∑ a, flat S (U.mulVec x) a v * f a‖ ^ 2
  simp only [mul_comm]

/-- A unit contraction on a block, in the current product coordinates. -/
def HasSliceContraction (U : Matrix (FullIdx m) (Fin r) F)
    (S : Finset (Fin d)) (δ : ℝ) : Prop :=
  ∃ f : Coord m S → F, (∑ a, ‖f a‖ ^ 2) = 1 ∧
    SliceLower (contractColumn f (moveBlock S U)) δ

private theorem carry_contraction (U : Matrix (FullIdx m) (Fin r) F)
    (D : ∀ i, Matrix (Fin (m i)) (Fin (m i)) F) (hd : ∀ i, (D i)ᴴ * D i = 1)
    (S : Finset (Fin d)) (h : HasSliceContraction U S γ) :
    HasSliceContraction (rowMap D * U) S γ := by
  obtain ⟨f, hf, hl⟩ := h
  let A := blockMap D S
  have ha : Aᴴ * A = 1 := block_frame D hd S
  have ht : (Aᵀ)ᴴ * Aᵀ = 1 := by
    have he := congrArg Matrix.transpose (mul_eq_one_comm.mp ha)
    rw [Matrix.transpose_mul, Matrix.transpose_one] at he
    simpa only [Matrix.transpose_conjTranspose, Matrix.conjTranspose_transpose] using he
  let g := (Aᵀ)ᴴ.mulVec f
  have hg : Aᵀ.mulVec g = f := by
    unfold g
    rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp ht, Matrix.one_mulVec]
  refine ⟨g, ?_, contract_change U D hd S f g hg hl⟩
  rw [← vector_frame _ ht g, hg, hf]

private theorem leading_site (U : Matrix (FullIdx m) (Fin r) F)
    (D : ∀ i, Matrix (Fin (m i)) (Fin (m i)) F) (hd : ∀ i, (D i)ᴴ * D i = 1)
    (i : Fin d) (a₀ : Fin (m i)) (f : Coord m {i} → F)
    (hf : ∀ a, D i a₀ a = f ((singletonCoord m i).symm a))
    (hl : SliceLower (contractColumn f (moveBlock {i} U)) γ) :
    SliceLower (siteSlice (rowMap D * U) i a₀) γ := by
  let e := singletonCoord m i
  let g : Coord m {i} → F := Pi.single (e.symm a₀) 1
  have hg : (blockMap D {i})ᵀ.mulVec g = f := by
    unfold g
    rw [Matrix.mulVec_single_one]
    funext a
    simp only [Matrix.col_apply, Matrix.transpose_apply, blockMap, Matrix.of_apply]
    rw [Finset.prod_eq_single_of_mem (⟨i, Finset.mem_singleton_self i⟩ :
      ({i} : Finset (Fin d))) (Finset.mem_univ _) (by
        intro x _ hx
        exact (hx (Subtype.ext (Finset.mem_singleton.mp x.property))).elim)]
    change D i a₀ (e a) = f a
    exact (hf _).trans (congrArg f (e.symm_apply_apply _))
  have he := contract_change U D hd {i} f g hg hl
  have hsite : contractColumn g (moveBlock {i} (rowMap D * U)) =
      siteSlice (rowMap D * U) i a₀ := by
    ext w j
    simp [g, contractColumn, siteSlice, Pi.single_apply, ite_mul, e]
  rwa [hsite] at he

theorem SliceLower.finrank_range [Fintype I] {U : Matrix I (Fin r) F}
    (hu : SliceLower U γ) (hγ : 0 < γ) : Module.finrank F U.mulVecLin.range = r := by
  have hi : Function.Injective U.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hne
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    have hp : 0 < ∑ i, ‖x i‖ ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hj)⟩
    have h := perturbed_slice_lower U U (δ := γ) (η := 0)
      (by simpa using hγ.le) (by simp [matrixSqF]) hu x
    rw [show U.mulVec x = 0 from hx] at h
    exact (mul_pos hγ hp).not_ge (by simpa using h)
  rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_fin]

/-- Outside at most 2(r-1) sites, put good singleton directions in the
first row of each basis change. Good pair contractions survive the change. -/
theorem exists_good_slice_axes (U : Matrix (FullIdx m) (Fin r) F)
    (a₀ : ∀ i, Fin (m i)) (hγ : 0 < γ) (hu : SliceLower U γ)
    (hc : 0 < c) (hblock : BlockLowerBound F r 2 n c) (hm : ∀ i, m i ≤ n) :
    ∃ (E : Finset (Fin d)) (D : ∀ i, Matrix (Fin (m i)) (Fin (m i)) F),
      E.card ≤ 2 * (r - 1) ∧ (∀ i, (D i)ᴴ * D i = 1) ∧
      (∀ i ∉ E, SliceLower (siteSlice (rowMap D * U) i (a₀ i)) (c * γ)) ∧
      ∀ S : Finset (Fin d), Disjoint S E → S.card = 2 →
        HasSliceContraction (rowMap D * U) S (c * γ) := by
  classical
  obtain ⟨E, he, hg⟩ := hblock.good_blocks hm U.mulVecLin.range (hu.finrank_range hγ)
  have hsite (i : Fin d) : ∃ D : Matrix (Fin (m i)) (Fin (m i)) F, Dᴴ * D = 1 ∧
      (i ∉ E → ∃ f : Coord m {i} → F,
        (∀ a, D (a₀ i) a = f ((singletonCoord m i).symm a)) ∧
        SliceLower (contractColumn f (moveBlock {i} U)) (c * γ)) := by
    by_cases hi : i ∈ E
    · exact ⟨1, by simp, fun h => (h hi).elim⟩
    obtain ⟨f, hf, hl⟩ := contract_lower U hu hc {i}
      (hg {i} (by simpa using hi) (by simp) (by simp))
    obtain ⟨D, hd, hd0⟩ := exists_first_row (a₀ i) (f ∘ (singletonCoord m i).symm)
      (((singletonCoord m i).symm.sum_comp (fun a => ‖f a‖ ^ 2)).trans hf)
    exact ⟨D, hd, fun _ => ⟨f, hd0, hl⟩⟩
  choose D hd hlead using hsite
  refine ⟨E, D, he, hd, ?_, ?_⟩
  · intro i hi
    obtain ⟨f, hf, hl⟩ := hlead i hi
    exact leading_site U D hd i (a₀ i) f hf hl
  intro S hS hcard
  exact carry_contraction U D hd S (contract_lower U hu hc S
    (hg S hS (by omega) hcard.le))

end SimApprox
end
end

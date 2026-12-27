module

public import SimApprox.Core.Words
public import SimApprox.Cut.Reindex

/-! # Exact reconstruction from the bounded word matrices

The kernel keeps the exceptional coordinates and a word on each side.
After exact repair, the regular sites act by two linear maps on the word
indices. Their coefficients may be arbitrarily large.
-/

@[expose] public section
noncomputable section
namespace SimApprox

variable {K α : Type} [Field K] {r d : ℕ} {m : Fin d → ℕ}

/-- Left multiplication on a finite-dimensional subalgebra is surjective
whenever the matrix is invertible in the ambient matrix ring. -/
theorem matrix_inv_mem (A : Subalgebra K (Matrix (Fin r) (Fin r) K))
    {H : Matrix (Fin r) (Fin r) K} (hH : H ∈ A) (hu : IsUnit H) : H⁻¹ ∈ A := by
  let f := LinearMap.mulLeft K (⟨H, hH⟩ : A)
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (hu.mul_right_injective (congrArg Subtype.val he))
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hf 1
  have h : H * x.val = 1 := congrArg Subtype.val hx
  have he : x.val = H⁻¹ := hu.mul_right_inj.mp
    (h.trans (H.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det H).mp hu)).symm)
  exact he ▸ x.property

section Maps
variable {ρ σ β γ ω : Type} [DecidableEq β] [DecidableEq γ]

/-- Keep the indicated exceptional coordinates and combine the word columns. -/
def wordMap (keep : ρ → β) (c : ρ → ω → K) : Matrix ρ (β × ω) K :=
  Matrix.of fun u x => if keep u = x.1 then c u x.2 else 0

private theorem sum_wordMap [Fintype β] [Fintype ω] (p : ρ → β)
    (c : ρ → ω → K) (f : β × ω → K) (u : ρ) :
    (∑ i, wordMap p c u i * f i) = ∑ w, c u w * f (p u, w) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [wordMap, Matrix.of_apply, ite_mul, zero_mul, Fintype.sum_ite_eq]

theorem wordMap_mul_apply {τ : Type} [Fintype β] [Fintype γ] [Fintype ω] [Fintype τ]
    (p : ρ → β) (q : σ → γ) (c : ρ → ω → K) (b : σ → τ → K)
    (M : Matrix (β × ω) (γ × τ) K) (u : ρ) (v : σ) :
    (wordMap p c * M * (wordMap q b).transpose) u v =
      ∑ w, ∑ t, c u w * M (p u, w) (q v, t) * b v t := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, mul_comm _ (wordMap q b v _)]
  rw [sum_wordMap]
  simp only [Matrix.mul_apply, sum_wordMap, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Maps

variable (T : α → Matrix (Fin r) (Fin r) K)

private theorem expand_pair [Fintype α] (x y : Fin r → K)
    {A B : Matrix (Fin r) (Fin r) K} {c b : Word α (r ^ 2) → K}
    (hc : ∑ w, c w • wordEval T w = A) (hb : ∑ t, b t • wordEval T t = B) :
    dotProduct x ((A * B).mulVec y) =
      ∑ w, ∑ t, c w * dotProduct x ((wordEval T w * wordEval T t).mulVec y) * b t := by
  rw [← hc, ← hb, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mulVec,
    Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro t _
  ac_rfl

section Products
open scoped IsMulCommutative

variable (hT : ∀ i j, Commute (T i) (T j))
    {G : Finset (Fin d)} (B : (i : G) → Fin (m i.val) → Algebra.adjoin K (Set.range T))

theorem comm_adjoin (hT : ∀ i j, Commute (T i) (T j)) :
    IsMulCommutative (Algebra.adjoin K (Set.range T)) :=
  Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact hT i j)

/-- Product on the regular sites G, with the empty product equal to the identity. -/
def siteProduct (a : Coord m G) : Algebra.adjoin K (Set.range T) :=
  let _ := comm_adjoin T hT
  ∏ i, B i (a i)

/-- Product over the regular sites lying in a cut U. It only uses their coordinates.
The other regular sites contribute the identity. -/
def cutProduct (U : Finset (Fin d)) (u : Coord m U) : Algebra.adjoin K (Set.range T) :=
  let _ := comm_adjoin T hT
  ∏ i : G, if h : i.val ∈ U then B i (u ⟨i.val, h⟩) else 1

@[simp] theorem siteProduct_empty
    (B₀ : (i : ↥(∅ : Finset (Fin d))) → Fin (m i.val) → Algebra.adjoin K (Set.range T))
    (a : Coord m ∅) : siteProduct T hT B₀ a = 1 := by
  simp [siteProduct]

theorem siteProduct_split (U : Finset (Fin d)) (a : FullIdx m) :
    siteProduct T hT B (split_equiv m G a).1 =
      cutProduct T hT B U (split_equiv m U a).1 *
      cutProduct T hT B Uᶜ (split_equiv m U a).2 := by
  let _ := comm_adjoin T hT
  unfold siteProduct cutProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i.val ∈ U
  · rw [dite_eq_left hi, dite_eq_right (show i.val ∉ Uᶜ by simp [hi]), mul_one]
    rfl
  · rw [dite_eq_right hi, dite_eq_left (Finset.mem_compl.mpr hi), one_mul]
    rfl

end Products

section Coordinates
variable {A D S : Finset (Fin d)}

/-- Read any exceptional block A after splitting D into S and its relative complement. -/
def coreCoord (h : A ⊆ D) (u : Coord m S) (v : Coord m (D \ S)) : Coord m A :=
  fun i => if hi : i.val ∈ S then u ⟨i.val, hi⟩
    else v ⟨i.val, Finset.mem_sdiff.mpr ⟨h i.property, hi⟩⟩

theorem coreCoord_split (h : A ⊆ D) (S : Finset (Fin d)) (a : FullIdx m) :
    coreCoord h (split_equiv m S a).1 (split_equiv m (D \ S) a).1 =
      (split_equiv m A a).1 := by
  funext i
  unfold coreCoord
  split <;> rfl

/-- Keep the exceptional row coordinates of the full cut U. -/
def coreRow (D U : Finset (Fin d)) (u : Coord m U) : Coord m (D ∩ U) :=
  fun i => u ⟨i.val, (Finset.mem_inter.mp i.property).2⟩

/-- Keep the exceptional column coordinates of the full cut U. -/
def coreCol (D U : Finset (Fin d)) (v : Coord m Uᶜ) : Coord m (D \ (D ∩ U)) :=
  fun i =>
    let hi := Finset.mem_sdiff.mp i.property
    v ⟨i.val, Finset.mem_compl.mpr (fun h => hi.2 (Finset.mem_inter.mpr ⟨hi.1, h⟩))⟩

end Coordinates

variable {E P : Finset (Fin d)} (C : Matrix (Coord m E) (Fin r) K)
  (L : Matrix (Coord m P) (Fin r) K)

/-- Equation (12). For S ⊆ P ∪ E its indices contain no regular site data. -/
def coreMatrix (S : Finset (Fin d)) :
    Matrix (Coord m S × Word α (r ^ 2))
      (Coord m ((P ∪ E) \ S) × Word α (r ^ 2)) K :=
  Matrix.of fun x y =>
    let e := coreCoord (show E ⊆ P ∪ E from Finset.subset_union_right) x.1 y.1
    let p := coreCoord (show P ⊆ P ∪ E from Finset.subset_union_left) x.1 y.1
    dotProduct (C e) ((wordEval T x.2 * wordEval T y.2).mulVec (L p))

theorem coreMatrix_apply_split (S : Finset (Fin d)) (a : FullIdx m)
    (w t : Word α (r ^ 2)) :
    coreMatrix T C L S ((split_equiv m S a).1, w)
      ((split_equiv m ((P ∪ E) \ S) a).1, t) =
      dotProduct (C (split_equiv m E a).1)
        ((wordEval T w * wordEval T t).mulVec (L (split_equiv m P a).1)) := by
  simp only [coreMatrix, Matrix.of_apply, coreCoord_split]

variable (hT : ∀ i j, Commute (T i) (T j)) (H : Matrix (Fin r) (Fin r) K)
    (B : (i : ↥((P ∪ E)ᶜ)) → Fin (m i.val) → Algebra.adjoin K (Set.range T))

/-- Equation (13) gives one array in the original field, before a cut is chosen. -/
def exactTensor : Arr K m :=
  fun a => dotProduct (C (split_equiv m E a).1)
    ((H⁻¹ * (siteProduct T hT B (split_equiv m (P ∪ E)ᶜ a).1).val).mulVec
      (L (split_equiv m P a).1))

variable [Fintype α]

/-- In every cut the inverse is absorbed on the row side. Both maps retain
the exceptional indices. Only the regular coordinates enter their coefficients. -/
theorem flat_exactTensor (hH : H ∈ Algebra.adjoin K (Set.range T)) (hu : IsUnit H)
    (U : Finset (Fin d)) :
    let D := P ∪ E
    let R : Algebra.adjoin K (Set.range T) := ⟨H⁻¹, matrix_inv_mem _ hH hu⟩
    flat U (exactTensor T C L hT H B) =
      wordMap (coreRow D U) (fun u => wordCoeffs T (R * cutProduct T hT B U u)) *
      coreMatrix T C L (D ∩ U) *
      (wordMap (coreCol D U) (fun v => wordCoeffs T (cutProduct T hT B Uᶜ v))).transpose := by
  intro D R
  apply Matrix.ext
  intro u v
  obtain ⟨a, ha⟩ := (split_equiv m U).surjective (u, v)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
  refine (flat_apply_split U (exactTensor T C L hT H B) a).trans ?_
  rw [wordMap_mul_apply]
  let X := R * cutProduct T hT B U (split_equiv m U a).1
  let Y := cutProduct T hT B Uᶜ (split_equiv m U a).2
  have hs : H⁻¹ * (siteProduct T hT B (split_equiv m Dᶜ a).1).val = X.val * Y.val := by
    rw [siteProduct_split T hT B U, Subalgebra.coe_mul, ← mul_assoc]
    rfl
  rw [exactTensor, hs, expand_pair T _ _ (wordCoeffs_spec T X) (wordCoeffs_spec T Y)]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro t _
  rw [← coreMatrix_apply_split T C L (D ∩ U) a w t]
  rfl

/-- Exact rank constraints on the bounded family (12) imply the same bound
on every flattening of the single reconstruction (13). -/
theorem exact_rank (hH : H ∈ Algebra.adjoin K (Set.range T)) (hu : IsUnit H)
    {n : ℕ} (h : ∀ S ⊆ P ∪ E, (coreMatrix T C L S).rank ≤ n) :
    AllCuts n (exactTensor T C L hT H B) := by
  intro U
  rw [flat_exactTensor T C L hT H B hH hu U]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (h _ Finset.inter_subset_left))

end SimApprox
end
end

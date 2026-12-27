module

public import SimApprox.Core.SiteReadout
public import SimApprox.Products.JointBounds

/-! # Reindexing ordered products by physical sites

For a commutative family the list product used in the quantitative
bounds agrees with the finite-set product used in word readout.
The coordinate change preserves array norms and the normalization
of the joint contraction, including on the empty block.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Finset Products
open scoped IsMulCommutative

variable {α H : Type} {d n k r : ℕ} {G U : Finset (Fin d)}

/-- Physical coordinates in the chosen order of a block. -/
def blockCoord (n : ℕ) (e : Fin k ≃ ↥U) :
    Coord (fun _ : Fin d => n) U ≃ (Fin k → Fin n) :=
  Equiv.arrowCongr e.symm (Equiv.refl _)

/-- The list of sites of the block in the ambient alphabet. -/
def blockSites (hU : U ⊆ G) (e : Fin k ≃ ↥U) (i : Fin k) : G :=
  ⟨(e i).val,hU (e i).property⟩

section Ordered

variable (T : α → Mat r) (hT : ∀ a b, Commute (T a) (T b))
    (B : (i : G) → Fin n → Algebra.adjoin ℂ (Set.range T))
    (F : Sites (↥G) (Fin n) H r) (hB : ∀ i a, F.B i a = (B i a).val)

include hB

theorem siteBlock_eq_block (hU : U ⊆ G) (e : Fin k ≃ ↥U)
    (a : Coord (fun _ : Fin d => n) U) :
    siteBlock (m := fun _ => n) T hT B hU a = F.block (blockSites hU e) (blockCoord n e a) := by
  let _ := comm_adjoin T hT
  let Z : ↥U → Algebra.adjoin ℂ (Set.range T) := fun i => B ⟨i.val,hU i.property⟩ (a i)
  have h : (∏ i, Z i) = (List.ofFn fun i => Z (e i)).prod := by
    rw [List.prod_ofFn]
    exact (e.prod_comp Z).symm
  change (Algebra.adjoin ℂ (Set.range T)).val (∏ i, Z i) = _
  rw [h,map_list_prod,List.map_ofFn]
  simp only [Sites.block,longProduct,hB]
  rfl

theorem siteProduct_eq_block (e : Fin k ≃ ↥G) (a : Coord (fun _ : Fin d => n) G) :
    (siteProduct (m := fun _ => n) T hT B a).val = F.block e (blockCoord n e a) :=
  siteBlock_eq_block T hT B F hB Subset.rfl e a

theorem arrayNorm_siteBlock (hU : U ⊆ G) (e : Fin k ≃ ↥U) :
    arrayNorm (siteBlock (m := fun _ => n) T hT B hU) = arrayNorm (F.block (blockSites hU e)) := by
  unfold arrayNorm
  apply congrArg Real.sqrt
  rw [← (blockCoord n e).sum_comp]
  exact sum_congr rfl fun a _ => congrArg matrixSqF (siteBlock_eq_block T hT B F hB hU e a)

theorem arrayNorm_siteProduct (e : Fin k ≃ ↥G) :
    arrayNorm (fun a => (siteProduct (m := fun _ => n) T hT B a).val) = arrayNorm (F.block e) :=
  arrayNorm_siteBlock T hT B F hB Subset.rfl e


theorem arrayNorm_siteBlock_sub (T' : α → Mat r) (hT' : ∀ a b, Commute (T' a) (T' b))
    (B' : (i : G) → Fin n → Algebra.adjoin ℂ (Set.range T'))
    (F' : Sites (↥G) (Fin n) H r) (hB' : ∀ i a, F'.B i a = (B' i a).val)
    (hU : U ⊆ G) (e : Fin k ≃ ↥U) :
    arrayNorm (siteBlock (m := fun _ => n) T hT B hU - siteBlock (m := fun _ => n) T' hT' B' hU) =
      arrayNorm (F.block (blockSites hU e) - F'.block (blockSites hU e)) := by
  unfold arrayNorm
  apply congrArg Real.sqrt
  rw [← (blockCoord n e).sum_comp]
  apply sum_congr rfl
  intro a _
  rw [Pi.sub_apply, Pi.sub_apply, siteBlock_eq_block T hT B F hB hU e,
    siteBlock_eq_block T' hT' B' F' hB' hU e]

theorem arrayNorm_siteProduct_sub (T' : α → Mat r) (hT' : ∀ a b, Commute (T' a) (T' b))
    (B' : (i : G) → Fin n → Algebra.adjoin ℂ (Set.range T'))
    (F' : Sites (↥G) (Fin n) H r) (hB' : ∀ i a, F'.B i a = (B' i a).val)
    (e : Fin k ≃ ↥G) :
    arrayNorm ((fun a => (siteProduct (m := fun _ => n) T hT B a).val) -
      (fun a => (siteProduct (m := fun _ => n) T' hT' B' a).val)) =
        arrayNorm (F.block e - F'.block e) :=
  arrayNorm_siteBlock_sub T hT B F hB T' hT' B' F' hB' Subset.rfl e

end Ordered

/-- Complex-linear functional with real coefficients in physical coordinates. -/
def blockFunctional (e : Fin k ≃ ↥U) (f : (Fin k → Fin n) → ℝ)
    (a : Coord (fun _ : Fin d => n) U) : ℂ := f (blockCoord n e a)

theorem blockFunctional_unit (e : Fin k ≃ ↥U) {f : (Fin k → Fin n) → ℝ}
    (hf : ∑ a, f a ^ 2 = 1) : ∑ a, ‖blockFunctional e f a‖ ^ 2 = 1 := by
  simpa [blockFunctional,Complex.norm_real] using
    ((blockCoord n e).sum_comp (fun a => f a ^ 2)).trans hf

theorem contract_siteBlock_eq_joint (T : α → Mat r) (hT : ∀ a b, Commute (T a) (T b))
    (B : (i : G) → Fin n → Algebra.adjoin ℂ (Set.range T))
    (F : Sites (↥G) (Fin n) H r) (hB : ∀ i a, F.B i a = (B i a).val)
    (hU : U ⊆ G) (e : Fin k ≃ ↥U) (f : (Fin k → Fin n) → ℝ) :
    contractMatrices (blockFunctional e f) (siteBlock (m := fun _ => n) T hT B hU) =
      F.jointMatrix (blockSites hU e) f := by
  rw [contractMatrices,Sites.jointMatrix,← (blockCoord n e).sum_comp]
  exact sum_congr rfl fun a _ => congrArg (fun z => blockFunctional e f a • z)
    (siteBlock_eq_block T hT B F hB hU e a)


/-- The sign functional in the coordinates of an arbitrary block of the
regular sites. Its matrix lies in every real subalgebra containing the
slices. In particular this keeps the real form whenever one is given. -/
theorem siteBlock_contraction [Fintype H] [Nonempty H] {ρ c : ℕ → ℝ}
    {d : ℕ → ℕ} {G U : (j : ℕ) → Finset (Fin (d j))}
    (hρ : IsScale ρ) (hr : 0 < r) (T : ℕ → α → Mat r)
    (hT : ∀ j a b, Commute (T j a) (T j b))
    (B : (j : ℕ) → (i : G j) → Fin n → Algebra.adjoin ℂ (Set.range (T j)))
    (F : (j : ℕ) → Sites (↥(G j)) (Fin n) H r) (hB : ∀ j i a, (F j).B i a = (B j i a).val)
    (hd : Moderate ρ (fun j => (d j : ℝ))) (hc : Moderate ρ c)
    (hf : ∀ j, (F j).Valid) (hb : ∀ j, (F j).Bounded (c j)) (hU : ∀ j, U j ⊆ G j) :
    ∃ f : (j : ℕ) → Coord (fun _ : Fin (d j) => n) (U j) → ℂ,
      let Z := fun j => contractMatrices (f j)
        (siteBlock (m := fun _ => n) (T j) (hT j) (B j) (hU j))
      (∀ j, ∑ a, ‖f j a‖ ^ 2 = 1) ∧
      (∀ j (D : Subalgebra ℝ (Mat r)), (∀ i a, (B j i a).val ∈ D) → Z j ∈ D) ∧
      (∀ j, IsUnit (Z j)) ∧ Moderate ρ (fun j => matrixSqF (Z j)) ∧
      Moderate ρ (fun j => frob ((Z j)⁻¹)) := by
  let k := fun j => Fintype.card (↥(U j))
  let e : (j : ℕ) → Fin (k j) ≃ ↥(U j) := fun j => (Fintype.equivFin _).symm
  have hk : Moderate ρ (fun j => (k j : ℝ)) := by
    apply hd.mono hρ
    refine Filter.Eventually.of_forall fun j => ?_
    simp only [Nat.abs_cast,k,Fintype.card_coe]
    exact_mod_cast ((card_le_univ (U j)).trans_eq (Fintype.card_fin _))
  obtain ⟨f,hf₁,_,hu,hm,hi⟩ := joint_contraction hρ hr F hk hc hf hb
    (fun j => blockSites (hU j) (e j))
  refine ⟨fun j => blockFunctional (e j) (f j),?_⟩
  dsimp only
  simp_rw [fun j => contract_siteBlock_eq_joint (T j) (hT j) (B j) (F j) (hB j) (hU j)
    (e j) (f j)]
  refine ⟨fun j => blockFunctional_unit (e j) (hf₁ j),?_,hu,?_,hi⟩
  · intro j D h
    exact Sites.jointMatrix_mem D (fun i a => by rw [hB]; exact h i a) _ _
  simpa only [frob_sq] using hm.pow hρ 2

end SimApprox
end
end

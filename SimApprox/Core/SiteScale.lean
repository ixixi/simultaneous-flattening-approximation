module

public import SimApprox.Core.BlockReadout

/-! # Products of the site normalizations on bounded blocks

A single moderate envelope bounds all products of boundedly many site
normalizations, including the corresponding products of the inverses.
The set of sites may vary without passing to a further subsequence.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Finset Products
open scoped IsMulCommutative

variable {α : Type} {r d : ℕ} {ρ : ℕ → ℝ}

section Product

variable {G U : Finset (Fin d)} (T : α → Mat r) (hT : ∀ a b, Commute (T a) (T b))
    (D : ↥G → Algebra.adjoin ℂ (Set.range T))

/-- The product of the normalizations on the indicated block. -/
def siteScale (hU : U ⊆ G) : Mat r :=
  let _ := comm_adjoin T hT
  (∏ i : U, D ⟨i.val,hU i.property⟩).val

theorem siteScale_mem (hU : U ⊆ G) : siteScale T hT D hU ∈ Algebra.adjoin ℂ (Set.range T) := by
  let _ := comm_adjoin T hT
  exact (∏ i : U, D ⟨i.val,hU i.property⟩).property

theorem siteScale_mem_real (hU : U ⊆ G) (A : Subalgebra ℝ (Mat r))
    (h : ∀ i, (D i).val ∈ A) : siteScale T hT D hU ∈ A := by
  let _ := comm_adjoin T hT
  exact prod_induction (fun i : U => D ⟨i.val,hU i.property⟩) (fun X => X.val ∈ A)
    (fun _ _ hx hy => A.mul_mem hx hy) A.one_mem (fun i _ => h _)

theorem siteScale_mul (E : ↥G → Algebra.adjoin ℂ (Set.range T))
    (h : ∀ i, (D i).val * (E i).val = 1) (hU : U ⊆ G) :
    siteScale T hT D hU * siteScale T hT E hU = 1 := by
  let _ := comm_adjoin T hT
  have he (i) : D i * E i = 1 := Subtype.ext (h i)
  unfold siteScale
  rw [← Subalgebra.coe_mul,← prod_mul_distrib]
  simp [he]

private theorem matrixSqF_prod_le {ι : Type} (f : ι → Algebra.adjoin ℂ (Set.range T))
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ i, matrixSqF (f i).val ≤ C) (s : Finset ι) :
    let _ := comm_adjoin T hT
    matrixSqF (∏ i ∈ s, f i).val ≤ C^s.card * matrixSqF (1 : Mat r) := by
  classical
  let _ := comm_adjoin T hT
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    dsimp only
    rw [prod_insert hi,Subalgebra.coe_mul,card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact (matrixSqF_mul_le _ _).trans (mul_le_mul (hf i) ih (matrixSqF_nonneg _) hc)

theorem siteScale_bound (hU : U ⊆ G) {C : ℝ} (hc : 1 ≤ C)
    (h : ∀ i, matrixSqF (D i).val ≤ C) {N : ℕ} (hN : U.card ≤ N) :
    matrixSqF (siteScale T hT D hU) ≤ C^N * matrixSqF (1 : Mat r) := by
  refine (matrixSqF_prod_le T hT (fun i : U => D ⟨i.val,hU i.property⟩)
    (zero_le_one.trans hc) (fun _ => h _) univ).trans ?_
  rw [card_univ,Fintype.card_coe]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hN) (matrixSqF_nonneg _)

end Product


theorem uniform_matrixSqF {I : ℕ → Type} (hρ : IsScale ρ)
    (A : (j : ℕ) → I j → Mat r) (hA : ∀ x y, UniformModerate ρ (fun j i => ‖A j i x y‖)) :
    UniformModerate ρ (fun j i => matrixSqF (A j i)) := by
  refine uniformModerate_sum_le hρ (fun j i x => ∑ y, ‖A j i x y‖ ^ 2) ?_
    (fun j i => (abs_of_nonneg (matrixSqF_nonneg (A j i))).le)
  intro x
  refine uniformModerate_sum_le hρ (fun j i y => ‖A j i x y‖ ^ 2) ?_
    (fun j i => (abs_of_nonneg (sum_nonneg fun y _ => sq_nonneg ‖A j i x y‖)).le)
  intro y
  simpa only [sq] using (hA x y).mul (hA x y) hρ

section Sequence

variable {d : ℕ → ℕ} {G U : (j : ℕ) → Finset (Fin (d j))}
    {T : ℕ → α → Mat r} (hT : ∀ j a b, Commute (T j a) (T j b))
    (D : (j : ℕ) → ↥(G j) → Algebra.adjoin ℂ (Set.range (T j)))

theorem siteScale_moderate (hρ : IsScale ρ) (hU : ∀ j, U j ⊆ G j)
    {N : ℕ} (hN : ∀ j, (U j).card ≤ N)
    (hD : ∀ x y, UniformModerate ρ (fun j i => ‖(D j i).val x y‖)) :
    Moderate ρ (fun j => matrixSqF (siteScale (T j) (hT j) (D j) (hU j))) := by
  obtain ⟨b,hb,he⟩ := uniform_matrixSqF hρ (fun j i => (D j i).val) hD
  have ha : Moderate ρ (fun j => |b j|) :=
    hb.mono hρ (Filter.Eventually.of_forall fun _ => by rw [abs_abs])
  have hm := ((moderate_const hρ 1).add ha hρ).pow hρ N
  apply (hm.mul (moderate_const hρ (matrixSqF (1 : Mat r))) hρ).mono hρ
  refine Filter.Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (matrixSqF_nonneg _)]
  refine le_trans ?_ (le_abs_self _)
  exact siteScale_bound _ _ _ (hU j) (le_add_of_nonneg_right (abs_nonneg _))
    (fun i => (le_abs_self _).trans ((he j i).trans
      ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)))) (hN j)

theorem siteScale_unit_moderate (hρ : IsScale ρ) (hU : ∀ j, U j ⊆ G j)
    {N : ℕ} (hN : ∀ j, (U j).card ≤ N)
    (E : (j : ℕ) → ↥(G j) → Algebra.adjoin ℂ (Set.range (T j)))
    (h : ∀ j i, (D j i).val * (E j i).val = 1)
    (hD : ∀ x y, UniformModerate ρ (fun j i => ‖(D j i).val x y‖))
    (hE : ∀ x y, UniformModerate ρ (fun j i => ‖(E j i).val x y‖)) :
    let A := fun j => siteScale (T j) (hT j) (D j) (hU j)
    (∀ j, IsUnit (A j)) ∧ Moderate ρ (fun j => matrixSqF (A j)) ∧
      Moderate ρ (fun j => frob ((A j)⁻¹)) := by
  intro A
  have hm := siteScale_moderate hT E hρ hU hN hE
  have he := fun j => siteScale_mul _ (hT j) (D j) (E j) (h j) (hU j)
  refine ⟨fun j => IsUnit.of_mul_eq_one _ (he j),siteScale_moderate hT D hρ hU hN hD,?_⟩
  simp only [A,fun j => Matrix.inv_eq_right_inv (he j)]
  exact hm.sqrt hρ

end Sequence
end SimApprox
end
end

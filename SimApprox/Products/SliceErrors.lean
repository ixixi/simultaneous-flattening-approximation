module

public import SimApprox.Products.SliceRows

/-! # From the fitted slices to the simultaneous projection

The interpolation error and the perturbation of the generators introduce
a negligible error on each active site. The reindexing lemma passes it to
the row model without counting the remaining label assignments.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products
open Filter

variable {ρ ε η : ℕ → ℝ} {r n : ℕ} {I : ℕ → Type} [∀ j, Fintype (I j)]
  {α κ : Type} [Fintype α] [Fintype κ]

omit [∀ j, Fintype (I j)] in
private theorem lift_small {u : ℕ → ℝ} (hu : Small ρ u) :
    UniformSmall ρ (fun j (_ : I j) => u j) :=
  fun k => (hu k).mono fun _ hj _ => hj

omit [Fintype α] in
/-- The original interpolation coefficients are retained. The distinguished
label uses the identity on both sides, even when the generators change. -/
theorem uniform_primarySlice_error [DecidableEq α] (hρ : IsScale ρ)
    (a₀ : α) (M : (j : ℕ) → I j → α → Mat r)
    (A T : ℕ → κ → Mat r) (c : (j : ℕ) → I j → α → κ → ℂ)
    (hbase : ∀ j i, M j i a₀ = 1)
    (hc : ∀ a k, UniformModerate ρ (fun j i => ‖c j i a k‖))
    (hη : Small ρ η) (hm : ∀ j i a x y,
      ‖M j i a x y - ∑ k, A j k x y * c j i a k‖ ≤ η j)
    (ht : ∀ k x y, Small ρ (fun j => ‖A j k x y - T j k x y‖)) :
    ∀ a x y, UniformSmall ρ
      (fun j i => ‖primarySlice (T j) (c j i) a₀ a x y - M j i a x y‖) := by
  intro a x y
  by_cases ha : a = a₀
  · simp only [ha,primarySlice_base,hbase,sub_self,norm_zero]
    exact lift_small (small_zero hρ)
  let Z := fun j i => ∑ k, A j k x y * c j i a k
  have h : UniformSmall ρ (fun j i => ‖Z j i - primarySlice (T j) (c j i) a₀ a x y‖) := by
    apply small_sum_le hρ (fun j i k => ‖A j k x y - T j k x y‖ * ‖c j i a k‖)
      (fun k => small_mul hρ (lift_small (ht k x y)) (hc a k))
    intro j i
    simp only [abs_norm,Z,primarySlice,ite_eq_right ha,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [mul_comm (c j i a k),← sub_mul,norm_mul]
  apply small_add_le hρ (lift_small hη) h
  intro j i
  rw [abs_norm,norm_sub_rev]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Z j i) _).trans (add_le_add (hm j i a x y) le_rfl)

theorem uniform_arrayNorm (hρ : IsScale ρ) (N : (j : ℕ) → I j → α → Mat r)
    (hs : ∀ a x y, UniformSmall ρ (fun j i => ‖N j i a x y‖)) :
    UniformSmall ρ (fun j i => arrayNorm (N j i)) := by
  let v (j) (i : I j) (p : α × Fin r × Fin r) := N j i p.1 p.2.1 p.2.2
  apply small_sum_le hρ (fun j i p => ‖v j i p‖) (fun p => hs p.1 p.2.1 p.2.2)
  intro j i
  rw [abs_of_nonneg (arrayNorm_nonneg _)]
  apply le_trans _ (vecNorm_le_sum (v j i))
  simp only [vecNorm,Fintype.sum_prod_type]
  exact le_rfl

variable {q g : ℕ → ℕ} {E : ℕ → Type} [∀ j, Fintype (E j)]
    (p : (j : ℕ) → ((Fin (g j) → Fin n) × E j) ≃ FullIdx (fun _ : Fin (q j) => n))
    (site : (j : ℕ) → Fin (g j) → Fin (q j))
    (hp : ∀ j a b i x, p j (Function.update a i x,b) =
      Function.update (p j (a,b)) (site j i) x)
    (Y : (j : ℕ) → Matrix (FullIdx (fun _ : Fin (q j) => n)) (Fin r) ℂ)

theorem moderate_sliceRows (hρ : IsScale ρ) (hY : ∀ j, matrixSqF (Y j) ≤ 4) :
    Moderate ρ (fun j => rowNorm (sliceRows (p j) (Y j))) := by
  apply (moderate_const hρ (√4)).mono hρ
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (rowNorm_nonneg _),sliceRows_norm]
  exact (Real.sqrt_le_sqrt (hY j)).trans (le_abs_self _)

include hp

theorem uniform_sliceRows (hρ : IsScale ρ) (a₀ : Fin n)
    (M N : (j : ℕ) → Fin (g j) → Fin n → Mat r)
    (hY : Moderate ρ (fun j => rowNorm (sliceRows (p j) (Y j))))
    (hε : Small ρ ε)
    (hfit : ∀ j i a, matrixSqF (siteSlice (Y j) (site j i) a -
      siteSlice (Y j) (site j i) a₀ * M j i a) ≤ ε j)
    (hM : ∀ a x y, UniformSmall ρ (fun j i => ‖N j i a x y - M j i a x y‖)) :
    UniformSmall ρ (fun j i => rowNorm (sliceRows (p j) (Y j) -
      fromBase (sliceRows (p j) (Y j)) i a₀ (N j i))) := by
  have h : UniformSmall ρ (fun j i => arrayNorm (M j i - N j i)) := by
    apply uniform_arrayNorm hρ
    intro a x y
    simp only [Pi.sub_apply,Matrix.sub_apply,norm_sub_rev (M _ _ _ _ _)]
    exact hM a x y
  apply small_add_le hρ (lift_small ((hε.mul_moderate (moderate_const hρ n) hρ).sqrt hρ))
    (small_mul hρ h (UniformModerate.const hY))
  intro j i
  rw [abs_of_nonneg (rowNorm_nonneg _),mul_comm (ε j),mul_comm (arrayNorm _),sliceRows_norm]
  exact sliceRows_defect_le (p j) (site j) (hp j) (Y j) i a₀ (M j i) (N j i) (hfit j i)

end SimApprox.Products
end
end

module

public import SimApprox.Products.Joint
public import SimApprox.Products.Frobenius
public import SimApprox.Algebra.SiteBounds

/-! # Moderate growth of the joint contraction and its inverse

The block itself has a growing number of coordinates. A norm-one functional
passes its array bound to one matrix. Inverting that matrix by the finite
geometric formula uses only sums and products of fixed lengths.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products
open Matrix Filter

variable {r : ℕ} {α H : Type} [Fintype α]

namespace Sites
variable {ι : Type} {d : ℕ} {F : Sites ι α H r}

/-- An empty block admits the constant unit functional with value one. -/
theorem jointMatrix_empty (F : Sites ι α H r) (e : Fin 0 → ι) :
    (∑ _a : Fin 0 → α, (1 : ℝ) ^ 2) = 1 ∧ F.jointMatrix e (fun _ => 1) = 1 := by
  simp [jointMatrix, block, longProduct]

/-- The coefficients are real, so the contraction preserves even a real
subalgebra of the ambient complex matrix algebra. -/
theorem jointMatrix_mem (D : Subalgebra ℝ (Mat r)) (h : ∀ i a, F.B i a ∈ D)
    (e : Fin d → ι) (f : (Fin d → α) → ℝ) : F.jointMatrix e f ∈ D := by
  apply D.sum_mem
  intro a _
  rw [Complex.coe_smul]
  apply D.smul_mem
  apply D.list_prod_mem
  intro M hM
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hM
  exact h _ _

theorem frob_jointMatrix_le (F : Sites ι α H r) (e : Fin d → ι) (f : (Fin d → α) → ℝ)
    (h : ∑ a, f a ^ 2 = 1) : frob (F.jointMatrix e f) ≤ arrayNorm (F.block e) := by
  have hu : vecNorm (fun a => (f a : ℂ)) = 1 := by
    simp [vecNorm,Complex.norm_real,h]
  exact (frob_scalar_contraction (fun a => (f a : ℂ)) (F.block e)).trans
    (by rw [hu,one_mul]; exact le_rfl)

end Sites

variable {ρ c : ℕ → ℝ} {M N : ℕ → Mat r}

private theorem frob_moderate_mul (hρ : IsScale ρ)
    (hm : Moderate ρ (fun j => frob (M j))) (hn : Moderate ρ (fun j => frob (N j))) :
    Moderate ρ (fun j => frob (M j * N j)) := by
  apply (hm.mul hn hρ).mono hρ
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (frob_nonneg _)]
  exact (frob_mul _ _).trans (le_abs_self _)

private theorem frob_moderate_smul (hρ : IsScale ρ) {z : ℕ → ℂ}
    (hz : Moderate ρ (fun j => ‖z j‖)) (hm : Moderate ρ (fun j => frob (M j))) :
    Moderate ρ (fun j => frob (z j • M j)) := by
  simp only [frob_smul]
  exact hz.mul hm hρ

private theorem frob_moderate_sum {A : Type} (hρ : IsScale ρ)
    (s : Finset A) (X : ℕ → A → Mat r) (hx : ∀ a, Moderate ρ (fun j => frob (X j a))) :
    Moderate ρ (fun j => frob (∑ a ∈ s, X j a)) := by
  apply (moderate_sum_fixed hρ s (fun j a => frob (X j a)) hx).mono hρ
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (frob_nonneg _)]
  exact (frob_sum _ _).trans (le_abs_self _)

private theorem frob_moderate_geometric (hρ : IsScale ρ)
    (hm : Moderate ρ (fun j => frob (M j))) :
    Moderate ρ (fun j => frob (∑ k ∈ Finset.range r, (1 - M j) ^ k)) := by
  have hq : Moderate ρ (fun j => frob (1 - M j)) := by
    apply ((moderate_const hρ (frob (1 : Mat r))).add hm hρ).mono hρ
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (frob_nonneg _),sub_eq_add_neg]
    exact (frob_add _ _).trans (by rw [frob_neg]; exact le_abs_self _)
  apply frob_moderate_sum hρ (Finset.range r) (fun j k => (1 - M j) ^ k)
  intro k
  induction k with
  | zero => simpa only [pow_zero] using moderate_const hρ (frob (1 : Mat r))
  | succ k ih => simpa only [pow_succ] using frob_moderate_mul hρ ih hq

variable {I : ℕ → Type} {d : ℕ → ℕ} [Fintype H]

/-- Fixed dimension and a fixed number of components suffice for a moderate
inverse. The character values may vary with the length of the block. -/
theorem moderate_jointInverse (hρ : IsScale ρ) (F : (j : ℕ) → Sites (I j) α H r)
    (e : (j : ℕ) → Fin (d j) → I j) (f : (j : ℕ) → (Fin (d j) → α) → ℝ)
    (hp : ∀ h, Moderate ρ (fun j => frob ((F j).P h)))
    (hm : Moderate ρ (fun j => frob ((F j).jointMatrix (e j) (f j))))
    (hz : ∀ h, Moderate ρ (fun j => ‖((F j).jointValue (e j) (f j) h)⁻¹‖)) :
    Moderate ρ (fun j => frob ((F j).jointInverse (e j) (f j))) := by
  unfold Sites.jointInverse
  apply frob_moderate_sum hρ Finset.univ (fun j h =>
    ((F j).jointValue (e j) (f j) h)⁻¹ •
      ((∑ k ∈ Finset.range r, (1 - ((F j).jointValue (e j) (f j) h)⁻¹ •
        (F j).jointMatrix (e j) (f j)) ^ k) * (F j).P h))
  intro h
  exact frob_moderate_smul hρ (hz h) (frob_moderate_mul hρ
    (frob_moderate_geometric hρ (frob_moderate_smul hρ (hz h) hm)) (hp h))

/-- One real unit functional on each block gives an invertible contraction
with moderate Frobenius norm and moderate inverse. -/
theorem joint_contraction [Nonempty H] (hρ : IsScale ρ) (hr : 0 < r)
    (F : (j : ℕ) → Sites (I j) α H r)
    (hd : Moderate ρ (fun j => (d j : ℝ))) (hc : Moderate ρ c)
    (hf : ∀ j, (F j).Valid) (hb : ∀ j, (F j).Bounded (c j))
    (e : (j : ℕ) → Fin (d j) → I j) :
    ∃ f : (j : ℕ) → (Fin (d j) → α) → ℝ,
      (∀ j, (∑ a, f j a ^ 2) = 1) ∧
      (∀ j h, 1 / (Real.sqrt 2 * (Fintype.card H : ℝ)) ≤ ‖(F j).jointValue (e j) (f j) h‖) ∧
      (∀ j, IsUnit ((F j).jointMatrix (e j) (f j))) ∧
      Moderate ρ (fun j => frob ((F j).jointMatrix (e j) (f j))) ∧
      Moderate ρ (fun j => frob (((F j).jointMatrix (e j) (f j))⁻¹)) := by
  choose f hu hval using fun j => (hf j).exists_joint (e j)
  obtain ⟨b,hb',hmax⟩ := uniform_products hρ hr F hd hc hf hb
  have hm : Moderate ρ (fun j => frob ((F j).jointMatrix (e j) (f j))) := by
    apply hb'.mono hρ
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (frob_nonneg _)]
    exact ((F j).frob_jointMatrix_le (e j) (f j) (hu j)).trans
      ((hmax j _ le_rfl (e j)).trans (le_abs_self _))
  have hp (h : H) : Moderate ρ (fun j => frob ((F j).P h)) := by
    apply hc.mono hρ
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (frob_nonneg _)]
    exact ((hb j).proj h).trans (le_abs_self _)
  have hpos : 0 < 1 / (Real.sqrt 2 * (Fintype.card H : ℝ)) := by
    have hH : 0 < Fintype.card H := Fintype.card_pos
    positivity
  have hz (h : H) : Moderate ρ (fun j => ‖((F j).jointValue (e j) (f j) h)⁻¹‖) := by
    apply (moderate_const hρ (1 / (Real.sqrt 2 * (Fintype.card H : ℝ)))⁻¹).mono hρ
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (norm_nonneg _),norm_inv]
    exact (inv_anti₀ hpos (hval j h)).trans (le_abs_self _)
  have hinv (j : ℕ) := (hf j).joint_mul_inverse (e j) (f j)
    (fun h => norm_pos_iff.mp (hpos.trans_le (hval j h)))
  refine ⟨f,hu,hval,fun j => IsUnit.of_mul_eq_one _ (hinv j),hm,?_⟩
  simp_rw [fun j => Matrix.inv_eq_right_inv (hinv j)]
  exact moderate_jointInverse hρ F e f hp hm hz

end SimApprox.Products
end
end

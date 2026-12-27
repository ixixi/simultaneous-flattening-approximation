module

public import SimApprox.Products.BlockStability

/-! # The factor H in the core equations

The two bounded products come from the base slice. A single functional
acts on the remaining block. Its choice precedes polynomial repair, and
it stays fixed when the normalization is recomputed.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products
open Matrix

variable {r s : ℕ} {α κ H : Type} [Fintype α]

namespace Sites
variable {ι : Type} {k l m : ℕ} {F : Sites ι α H r}

/-- The product of the two short normalizations with the joint contraction. -/
def coreFactor (F : Sites ι α H r) (a₀ : α) (u : Fin k → ι) (v : Fin l → ι)
    (e : Fin m → ι) (f : (Fin m → α) → ℝ) : Mat r :=
  F.baseBlock a₀ u * F.baseBlock a₀ v * F.jointMatrix e f

omit [Fintype α] in
theorem baseBlock_mem (D : Subalgebra ℝ (Mat r)) (h : ∀ i a, F.B i a ∈ D)
    (a₀ : α) (u : Fin k → ι) : F.baseBlock a₀ u ∈ D := by
  apply D.list_prod_mem
  intro M hM
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hM
  exact h _ _

theorem coreFactor_mem (D : Subalgebra ℝ (Mat r)) (h : ∀ i a, F.B i a ∈ D)
    (a₀ : α) (u : Fin k → ι) (v : Fin l → ι) (e : Fin m → ι) (f : (Fin m → α) → ℝ) :
    F.coreFactor a₀ u v e f ∈ D :=
  D.mul_mem (D.mul_mem (baseBlock_mem D h a₀ u) (baseBlock_mem D h a₀ v))
    (jointMatrix_mem D h e f)

end Sites

variable {ρ : ℕ → ℝ} {I : ℕ → Type} [∀ j, Fintype (I j)]
  [Fintype κ] [DecidableEq α] [Fintype H] [DecidableEq H] [Nonempty H]
  {T T' : ℕ → κ → Mat r} {P P' : ℕ → H → Mat r} {lam lam' : ℕ → H → κ → ℂ}
  {c : (j : ℕ) → I j → α → κ → ℂ} {k l m : ℕ → ℕ}

omit [Nonempty H] [∀ j, Fintype (I j)] in
theorem normalized_base_units (hρ : IsScale ρ)
    (hc : ∀ a x, UniformModerate ρ (fun j i => ‖c j i a x‖))
    (hl : ∀ h x, Moderate ρ (fun j => ‖lam j h x‖))
    (hp : ∀ h b t, Moderate ρ (fun j => ‖P j h b t‖))
    (h : ∀ j, Laws (T j) (lam j) (P j)) (a₀ : α) :
    let F := fun j => normalizedSites (T j) (lam j) (P j) (c j) a₀
    (∀ j i, IsUnit ((F j).B i a₀)) ∧
    UniformModerate ρ (fun j i => frob (((F j).B i a₀)⁻¹)) := by
  intro F
  let M (j) (i : I j) := primaryInvD (P j) (primaryEval (lam j) (c j i) a₀)
  have hi (j) (i : I j) : (F j).B i a₀ * M j i = 1 := by
    simp only [F,normalizedSites,primaryB,primarySlice_base,Matrix.one_mul]
    exact primaryD_mul_inv (h j).mul (h j).sum a₀ (primaryEval_base _ _ _)
  refine ⟨fun j i => IsUnit.of_mul_eq_one _ (hi j i),?_⟩
  simp_rw [fun j i => Matrix.inv_eq_right_inv (hi j i)]
  exact uniform_frob hρ M (uniform_normalization hρ P lam c hp hl hc a₀).2.2

/-- Stability for a functional chosen before perturbing the polynomial tuple. -/
theorem stable_coreFactor (hρ : IsScale ρ) (hr : 0 < r)
    (hc : ∀ a x, UniformModerate ρ (fun j i => ‖c j i a x‖))
    (ht : ∀ x b t, Perturbation ρ (fun j => T j x b t) (fun j => T' j x b t))
    (hl : ∀ h x, Perturbation ρ (fun j => lam j h x) (fun j => lam' j h x))
    (hp : ∀ h b t, Perturbation ρ (fun j => P j h b t) (fun j => P' j h b t))
    (h : ∀ j, Laws (T j) (lam j) (P j)) (h' : ∀ j, Laws (T' j) (lam' j) (P' j))
    (a₀ : α) (hk : ∀ j, k j ≤ s) (hl' : ∀ j, l j ≤ s)
    (hm : Moderate ρ (fun j => (m j : ℝ)))
    (u : (j : ℕ) → Fin (k j) → I j) (v : (j : ℕ) → Fin (l j) → I j)
    (e : (j : ℕ) → Fin (m j) → I j) (f : (j : ℕ) → (Fin (m j) → α) → ℝ)
    (hg : ∀ j, (normalizedSites (T j) (lam j) (P j) (c j) a₀).GoodJoint (e j) (f j)) :
    let F := fun j => normalizedSites (T j) (lam j) (P j) (c j) a₀
    let F' := fun j => normalizedSites (T' j) (lam' j) (P' j) (c j) a₀
    StableUnit ρ (fun j => (F j).coreFactor a₀ (u j) (v j) (e j) (f j))
      (fun j => (F' j).coreFactor a₀ (u j) (v j) (e j) (f j)) := by
  intro F F'
  have hs := stable_normalization hρ hc ht hl hp a₀
  have hf (j) : (F j).Valid := normalized_valid hr (h j) (c j) a₀
  have hf' (j) : (F' j).Valid := normalized_valid hr (h' j) (c j) a₀
  obtain ⟨hu,hi⟩ := normalized_base_units hρ hc (fun a x => (hl a x).moderate)
    (fun a b t => (hp a b t).moderate) h a₀
  exact ((hs.baseBlock hρ hr hf hf' a₀ hu hi hk u).mul
    (hs.baseBlock hρ hr hf hf' a₀ hu hi hl' v) hρ).mul
      (hs.jointMatrix hρ hr hm hf hf' e f hg) hρ

private theorem perturb_self (hρ : IsScale ρ) {x : ℕ → ℂ}
    (h : Moderate ρ (fun j => ‖x j‖)) : Perturbation ρ x x :=
  ⟨h,by simpa using small_zero hρ⟩

/-- The functional and all original bounds can be selected using just the
unperturbed tuple. The same data restrict to any subsequent subsequence. -/
theorem exists_coreFactor (hρ : IsScale ρ) (hr : 0 < r)
    (hc : ∀ a x, UniformModerate ρ (fun j i => ‖c j i a x‖))
    (ht : ∀ x b t, Moderate ρ (fun j => ‖T j x b t‖))
    (hl : ∀ h x, Moderate ρ (fun j => ‖lam j h x‖))
    (hp : ∀ h b t, Moderate ρ (fun j => ‖P j h b t‖))
    (h : ∀ j, Laws (T j) (lam j) (P j))
    (a₀ : α) (hk : ∀ j, k j ≤ s) (hl' : ∀ j, l j ≤ s)
    (hm : Moderate ρ (fun j => (m j : ℝ)))
    (u : (j : ℕ) → Fin (k j) → I j) (v : (j : ℕ) → Fin (l j) → I j)
    (e : (j : ℕ) → Fin (m j) → I j) :
    let F := fun j => normalizedSites (T j) (lam j) (P j) (c j) a₀
    ∃ f : (j : ℕ) → (Fin (m j) → α) → ℝ,
      let A := fun j => (F j).coreFactor a₀ (u j) (v j) (e j) (f j)
      (∀ j, (F j).GoodJoint (e j) (f j)) ∧ (∀ j, IsUnit (A j)) ∧
      Moderate ρ (fun j => frob (A j)) ∧ Moderate ρ (fun j => frob ((A j)⁻¹)) := by
  intro F
  choose f hg using fun j => (normalized_valid hr (h j) (c j) a₀).exists_goodJoint (e j)
  have hu := stable_coreFactor hρ hr hc (fun x b t => perturb_self hρ (ht x b t))
    (fun h x => perturb_self hρ (hl h x)) (fun h b t => perturb_self hρ (hp h b t))
    h h a₀ hk hl' hm u v e f hg
  exact ⟨f,hg,hu.unit,hu.moderate,hu.inv⟩

end SimApprox.Products
end
end

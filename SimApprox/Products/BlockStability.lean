module

public import SimApprox.Products.UnitStability
public import SimApprox.Products.Recompute

/-! # The short base products and the long joint contraction -/

@[expose] public section
noncomputable section
namespace SimApprox.Products
open Matrix Filter

variable {r s : ℕ} {ρ : ℕ → ℝ} {I : ℕ → Type} {α H : Type}

private theorem prod_unit_bound (L : List (Mat r)) {b : ℝ}
    (hu : ∀ X ∈ L, IsUnit X ∧ frob X⁻¹ ≤ b) :
    IsUnit L.prod ∧ frob L.prod⁻¹ ≤ frob (1 : Mat r) * b ^ L.length := by
  induction L with
  | nil => simp
  | cons X L ih =>
    obtain ⟨hx,hbx⟩ := hu X (List.mem_cons_self ..)
    obtain ⟨hl,hbl⟩ := ih (fun Y hy => hu Y (.tail _ hy))
    rw [List.prod_cons,Matrix.mul_inv_rev,List.length_cons,pow_succ,← mul_assoc]
    exact ⟨hx.mul hl,(frob_mul _ _).trans
      (mul_le_mul hbl hbx (frob_nonneg _) ((frob_nonneg _).trans hbl))⟩

theorem uniform_frob (hρ : IsScale ρ) (M : (j : ℕ) → I j → Mat r)
    (hm : ∀ x y, UniformModerate ρ (fun j i => ‖M j i x y‖)) :
    UniformModerate ρ (fun j i => frob (M j i)) := by
  apply UniformModerate.sqrt _ hρ
  apply uniformModerate_sum_le hρ (fun j i x => ∑ y, ‖M j i x y‖ ^ 2)
  · intro x
    apply uniformModerate_sum_le hρ (fun j i y => ‖M j i x y‖ ^ 2)
    · intro y
      simp only [sq]
      exact (hm x y).mul (hm x y) hρ
    · exact fun _ _ => (abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)).le
  · exact fun j i => (abs_of_nonneg (matrixSqF_nonneg (M j i))).le

private theorem frob_block_le {A : Type} [Fintype A] (X : A → Mat r) (a : A) :
    frob (X a) ≤ arrayNorm X :=
  Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun x => matrixSqF (X x)) (fun _ _ => matrixSqF_nonneg _) (Finset.mem_univ a))

namespace Sites
variable {ι : Type} {d : ℕ} (F : Sites ι α H r)

/-- The product of the base slices on an ordered set of sites. -/
def baseBlock (a₀ : α) (e : Fin d → ι) : Mat r := F.block e (fun _ => a₀)

variable [Fintype α] [Fintype H]

/-- Conditions on the unperturbed block alone. -/
structure GoodJoint (e : Fin d → ι) (f : (Fin d → α) → ℝ) : Prop where
  unit : ∑ a, f a ^ 2 = 1
  lower : ∀ h, 1 / (Real.sqrt 2 * (Fintype.card H : ℝ)) ≤ ‖F.jointValue e f h‖

variable {F}
theorem Valid.exists_goodJoint [Nonempty H] (hf : F.Valid) (e : Fin d → ι) :
    ∃ f, F.GoodJoint e f := by
  obtain ⟨f,hu,hl⟩ := hf.exists_joint e
  exact ⟨f,hu,hl⟩

omit [Fintype H] in
theorem frob_jointMatrix_sub_le (F F' : Sites ι α H r)
    (e : Fin d → ι) (f : (Fin d → α) → ℝ) (hu : ∑ a, f a ^ 2 = 1) :
    frob (F.jointMatrix e f - F'.jointMatrix e f) ≤ arrayNorm (F.block e - F'.block e) := by
  have h : vecNorm (fun a => (f a : ℂ)) = 1 := by simp [vecNorm,Complex.norm_real,hu]
  rw [jointMatrix,jointMatrix,← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  exact (frob_scalar_contraction (fun a => (f a : ℂ)) (F.block e - F'.block e)).trans
    (by rw [h,one_mul]; exact le_rfl)

end Sites

variable [∀ j, Fintype (I j)] [Fintype α] [Fintype H] {d : ℕ → ℕ}
  {F F' : (j : ℕ) → Sites (I j) α H r}

/-- Boundedly many base slices. The local inverse bound is required only
for the original data. -/
theorem StableSites.baseBlock (hs : StableSites ρ F F') (hρ : IsScale ρ) (hr : 0 < r)
    (hf : ∀ j, (F j).Valid) (hf' : ∀ j, (F' j).Valid) (a₀ : α)
    (hu : ∀ j i, IsUnit ((F j).B i a₀))
    (hi : UniformModerate ρ (fun j i => frob (((F j).B i a₀)⁻¹)))
    (hd : ∀ j, d j ≤ s) (e : (j : ℕ) → Fin (d j) → I j) :
    StableUnit ρ (fun j => (F j).baseBlock a₀ (e j)) (fun j => (F' j).baseBlock a₀ (e j)) := by
  obtain ⟨c,ε,hc,hε,hm⟩ := hs.products (D := fun _ => s) hρ hr (moderate_const hρ _) hf hf'
  obtain ⟨b,hb,hbi⟩ := hi
  let B (j : ℕ) := 1 + |b j|
  have hB : Moderate ρ B := (moderate_const hρ 1).add
    (hb.mono hρ (v := fun j => |b j|) (by simp)) hρ
  have h1 (j) : 1 ≤ B j := le_add_of_nonneg_right (abs_nonneg _)
  have hbound (j) : IsUnit ((F j).baseBlock a₀ (e j)) ∧
      frob (((F j).baseBlock a₀ (e j))⁻¹) ≤ frob (1 : Mat r) * B j ^ s := by
    let L := List.ofFn fun k => (F j).B (e j k) a₀
    have hh (X : Mat r) (hx : X ∈ L) : IsUnit X ∧ frob X⁻¹ ≤ B j := by
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨hu _ _,(le_abs_self _).trans ((hbi j _).trans
        ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)))⟩
    obtain ⟨h,h'⟩ := prod_unit_bound L hh
    have hl : L.length ≤ s := by simpa [L] using hd j
    exact ⟨h,h'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h1 j) hl) (frob_nonneg _))⟩
  refine ⟨fun j => (hbound j).1, hc.mono hρ ?_,
    ((moderate_const hρ (frob (1 : Mat r))).mul (hB.pow hρ s) hρ).mono hρ ?_, hε.mono ?_⟩
  · refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (frob_nonneg _)]
    exact (frob_block_le _ (fun _ => a₀)).trans ((hm j _ (hd j) (e j)).1.trans (le_abs_self _))
  · refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (frob_nonneg _)]
    exact (hbound j).2.trans (le_abs_self _)
  · refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (frob_nonneg _)]
    exact (frob_block_le ((F j).block (e j) - (F' j).block (e j)) (fun _ => a₀)).trans
      ((hm j _ (hd j) (e j)).2.trans (le_abs_self _))

/-- The same chosen functional is used on both sides of the perturbation. -/
theorem StableSites.jointMatrix [Nonempty H] (hs : StableSites ρ F F')
    (hρ : IsScale ρ) (hr : 0 < r) (hd : Moderate ρ (fun j => (d j : ℝ)))
    (hf : ∀ j, (F j).Valid) (hf' : ∀ j, (F' j).Valid)
    (e : (j : ℕ) → Fin (d j) → I j) (f : (j : ℕ) → (Fin (d j) → α) → ℝ)
    (hg : ∀ j, (F j).GoodJoint (e j) (f j)) :
    StableUnit ρ (fun j => (F j).jointMatrix (e j) (f j))
      (fun j => (F' j).jointMatrix (e j) (f j)) := by
  obtain ⟨b,ε,hb,hε,hmax⟩ := hs.products hρ hr hd hf hf'
  obtain ⟨c,_,hc,_,hC,_,_⟩ := hs.envelopes hρ
  have hm : Moderate ρ (fun j => frob ((F j).jointMatrix (e j) (f j))) := by
    apply hb.mono hρ
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (frob_nonneg _)]
    exact ((F j).frob_jointMatrix_le (e j) (f j) (hg j).unit).trans
      ((hmax j _ le_rfl (e j)).1.trans (le_abs_self _))
  have hp (h : H) : Moderate ρ (fun j => frob ((F j).P h)) := by
    apply hc.mono hρ
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (frob_nonneg _)]
    exact ((hC j).proj h).trans (le_abs_self _)
  have hpos : 0 < 1 / (Real.sqrt 2 * (Fintype.card H : ℝ)) := by
    have hH : 0 < Fintype.card H := Fintype.card_pos
    positivity
  have hz (h : H) : Moderate ρ (fun j => ‖((F j).jointValue (e j) (f j) h)⁻¹‖) := by
    apply (moderate_const hρ (1 / (Real.sqrt 2 * (Fintype.card H : ℝ)))⁻¹).mono hρ
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (norm_nonneg _),norm_inv]
    exact (inv_anti₀ hpos ((hg j).lower h)).trans (le_abs_self _)
  have hinv (j : ℕ) := (hf j).joint_mul_inverse (e j) (f j)
    (fun h => norm_pos_iff.mp (hpos.trans_le ((hg j).lower h)))
  refine ⟨fun j => IsUnit.of_mul_eq_one _ (hinv j),hm,?_,hε.mono ?_⟩
  · simp_rw [fun j => Matrix.inv_eq_right_inv (hinv j)]
    exact moderate_jointInverse hρ F e f hp hm hz
  · refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (frob_nonneg _)]
    exact ((F j).frob_jointMatrix_sub_le (F' j) (e j) (f j) (hg j).unit).trans
      ((hmax j _ le_rfl (e j)).2.trans (le_abs_self _))

end SimApprox.Products
end
end

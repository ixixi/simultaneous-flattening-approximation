module

public import SimApprox.Core.Letters
public import SimApprox.Algebra.SiteBounds

/-! # Propagation of errors in the letter functionals

The number of letters is fixed before taking the limit. The rows themselves
live in varying coordinate spaces. Their error after contraction is measured
in the fixed matrix algebra by the squared Frobenius norm.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Finset Filter

variable {F α : Type} [NormedField F] {r s t l : ℕ} {ρ : ℕ → ℝ}

/-- A matrix estimate with a moderate target and negligible squared error. -/
structure ReadEstimate (ρ : ℕ → ℝ) (X Y : ℕ → Matrix (Fin r) (Fin r) F) : Prop where
  target : Moderate ρ (fun j => matrixSqF (Y j))
  error : Small ρ (fun j => matrixSqF (X j - Y j))

variable {X Y U V : ℕ → Matrix (Fin r) (Fin r) F}

theorem ReadEstimate.refl (hρ : IsScale ρ)
    (h : Moderate ρ (fun j => matrixSqF (X j))) : ReadEstimate ρ X X :=
  ⟨h,by simpa [matrixSqF] using small_zero hρ⟩

theorem ReadEstimate.actual (h : ReadEstimate ρ X Y) (hρ : IsScale ρ) :
    Moderate ρ (fun j => matrixSqF (X j)) := by
  apply ((moderate_const hρ 2).mul (h.error.moderate.add h.target hρ) hρ).mono hρ
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (matrixSqF_nonneg _)]
  have he := matrixSqF_sub_le (X j) (Y j) 0
  rw [sub_zero,sub_zero] at he
  exact he.trans (le_abs_self _)

theorem ReadEstimate.mul (h : ReadEstimate ρ X Y) (g : ReadEstimate ρ U V) (hρ : IsScale ρ) :
    ReadEstimate ρ (fun j => X j * U j) (fun j => Y j * V j) := by
  constructor
  · apply (h.target.mul g.target hρ).mono hρ
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (matrixSqF_nonneg _)]
    exact (matrixSqF_mul_le _ _).trans (le_abs_self _)
  have h₁ := h.error.mul_moderate (g.actual hρ) hρ
  have h₂ := g.error.mul_moderate h.target hρ
  apply ((h₁.add h₂ hρ).mul_moderate (moderate_const hρ 2) hρ).mono
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (matrixSqF_nonneg _),mul_comm _ (2:ℝ)]
  refine (matrixSqF_sub_le _ (Y j * U j) _).trans (le_trans ?_ (le_abs_self _))
  rw [← Matrix.sub_mul,← Matrix.mul_sub,mul_comm (matrixSqF (U j - V j))]
  exact mul_le_mul_of_nonneg_left (add_le_add (matrixSqF_mul_le _ _) (matrixSqF_mul_le _ _))
    zero_le_two

theorem ReadEstimate.of_entries (hρ : IsScale ρ)
    (hy : ∀ x y, Moderate ρ (fun j => ‖Y j x y‖))
    (he : ∀ x y, Small ρ (fun j => ‖X j x y - Y j x y‖)) : ReadEstimate ρ X Y := by
  constructor
  · exact moderate_sum_fixed hρ univ (fun j x => ∑ y, ‖Y j x y‖ ^ 2)
      (fun x => moderate_sum_fixed hρ univ (fun j y => ‖Y j x y‖ ^ 2)
        fun y => (hy x y).pow hρ 2)
  simp only [matrixSqF,Matrix.sub_apply,sq]
  exact small_finite_sum hρ (fun x => small_finite_sum hρ
    (fun y => (he x y).mul_moderate (he x y).moderate hρ))

theorem ReadEstimate.ordered (hρ : IsScale ρ) (n : ℕ)
    (A B : ℕ → Fin n → Matrix (Fin r) (Fin r) F)
    (h : ∀ i, ReadEstimate ρ (fun j => A j i) (fun j => B j i)) :
    ReadEstimate ρ (fun j => (List.ofFn (A j)).prod) (fun j => (List.ofFn (B j)).prod) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero,List.prod_nil]
    exact ReadEstimate.refl hρ (moderate_const hρ _)
  | succ n ih =>
    simp only [List.ofFn_succ,List.prod_cons]
    exact (h 0).mul (ih (fun j i => A j i.succ) (fun j i => B j i.succ)
      fun i => h i.succ) hρ

theorem readProduct_estimate (hρ : IsScale ρ)
    (R : ℕ → Fin s → α → Matrix (Fin r) (Fin r) F)
    (T : ℕ → α → Matrix (Fin r) (Fin r) F)
    (h : ∀ b a, ReadEstimate ρ (fun j => R j b a) (fun j => T j a)) (w : Word α s) :
    ReadEstimate ρ (fun j => readProduct (R j) w) (fun j => wordEval (T j) w) := by
  simp only [wordEval,List.map_ofFn,readProduct]
  exact ReadEstimate.ordered hρ w.1.val _ _ (fun i => h _ _)


private theorem small_read_trans {a b c : ℕ → F} (hρ : IsScale ρ)
    (h : Small ρ (fun j => ‖a j - b j‖)) (g : Small ρ (fun j => ‖b j - c j‖)) :
    Small ρ (fun j => ‖a j - c j‖) := by
  apply (h.add g hρ).mono
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le_norm_sub_add_norm_sub (a j) (b j) (c j)).trans (le_abs_self _)

/-- Stability of one letter after the pivots and target generators have
both been corrected. The pivot labels may change with the sequence. -/
theorem readLetter_estimate {I J : ℕ → Type} [∀ j, DecidableEq (I j)]
    {C η : ℕ → ℝ} (hρ : IsScale ρ) (hC : Moderate ρ C) (hη : Small ρ η)
    {A : (j : ℕ) → J j → Matrix (Fin r) (Fin r) F}
    {site : (j : ℕ) → J j → Finset (I j)} {E : (j : ℕ) → Finset (I j)}
    {p : (j : ℕ) → Fin t → Fin l → J j}
    {c : (j : ℕ) → Fin t → J j → Fin l → F}
    (h : ∀ j, SpanGroups (generatorColumns (A j)) (site j) (E j) (p j) (c j) (C j) (η j))
    (σ : Fin s → Fin t) (v : (j : ℕ) → α → J j)
    (hv : ∀ j a, Disjoint (site j (v j a)) (E j))
    (Y : ℕ → Fin s → Fin l → Matrix (Fin r) (Fin r) F)
    (T : ℕ → α → Matrix (Fin r) (Fin r) F)
    (ht : ∀ a x y, Moderate ρ (fun j => ‖T j a x y‖))
    (hY : ∀ b i x y, Small ρ (fun j => ‖Y j b i x y - A j (p j (σ b) i) x y‖))
    (hT : ∀ a x y, Small ρ (fun j => ‖A j (v j a) x y - T j a x y‖))
    (b : Fin s) (a : α) :
    ReadEstimate ρ (fun j => readLetter (Y j) (fun i z => c j (σ i) (v j z)) b a)
      (fun j => T j a) := by
  apply ReadEstimate.of_entries hρ (ht a)
  intro x y
  let Y₀ := fun j (i : Fin s) k => A j (p j (σ i) k)
  let c₀ := fun j (i : Fin s) z => c j (σ i) (v j z)
  have h₁ : Small ρ (fun j => ‖readLetter (Y₀ j) (c₀ j) b a x y - A j (v j a) x y‖) := by
    apply hη.mono
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (norm_nonneg _),norm_sub_rev]
    exact ((h j).readLetter σ (v j) (hv j) b a x y).trans (le_abs_self _)
  apply small_read_trans hρ _ (small_read_trans hρ h₁ (hT a x y))
  have hc (i : Fin l) : Moderate ρ (fun j => ‖c₀ j b a i‖) := by
    apply hC.mono hρ
    exact Eventually.of_forall fun j => by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact ((h j).coeff _ _ _).trans (le_abs_self _)
  have he := small_finite_sum hρ (f := fun j i =>
      ‖Y j b i x y - Y₀ j b i x y‖ * ‖c₀ j b a i‖)
    (fun i => (hY b i x y).mul_moderate (hc i) hρ)
  apply he.mono
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  simp only [c₀,readLetter,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,← sum_sub_distrib,
    ← mul_sub]
  refine (norm_sum_le _ _).trans (le_trans ?_ (le_abs_self _))
  apply sum_le_sum
  intro i _
  rw [norm_mul,mul_comm]

/-- Equation (11) in squared-error form for varying groups of physical
sites. The products D are the common normalizations on this side. -/
theorem contract_letterRows_estimate {I : ℕ → Type}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] (hρ : IsScale ρ)
    {B : (j : ℕ) → I j → Matrix (Fin r) (Fin r) F} {D : ℕ → Matrix (Fin r) (Fin r) F}
    {Y : ℕ → Fin s → Fin l → Matrix (Fin r) (Fin r) F}
    (h : ∀ j, ReadsGroups (B j) (D j) (Y j))
    (c : ℕ → Fin s → α → Fin l → F) (T : ℕ → α → Matrix (Fin r) (Fin r) F)
    (hD : Moderate ρ (fun j => matrixSqF (D j)))
    (he : ∀ b a, ReadEstimate ρ (fun j => readLetter (Y j) (c j) b a) (fun j => T j a))
    (w : Word α s) :
    ReadEstimate ρ (fun j => contractMatrices (letterRows (h j) (c j) w) (B j))
      (fun j => D j * wordEval (T j) w) := by
  simp only [contract_letterRows]
  exact (ReadEstimate.refl hρ hD).mul (readProduct_estimate hρ (fun j =>
    readLetter (Y j) (c j)) T he w) hρ

end SimApprox
end
end

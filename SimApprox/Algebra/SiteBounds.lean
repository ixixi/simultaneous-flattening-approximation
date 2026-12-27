module

public import SimApprox.Algebra.Normalize
public import SimApprox.Scale.Uniform

/-! # Uniform bounds for the normalization at a varying set of sites -/

@[expose] public section
noncomputable section
namespace SimApprox
open Filter Matrix

variable {ρ : ℕ → ℝ} {ι : ℕ → Type} {u v : (j : ℕ) → ι j → ℝ}

/-- There is a single moderate sequence bounding all sites. -/
def UniformModerate (ρ : ℕ → ℝ) {ι : ℕ → Type} (u : (j : ℕ) → ι j → ℝ) : Prop :=
  ∃ b : ℕ → ℝ, Moderate ρ b ∧ ∀ j i, |u j i| ≤ b j

theorem UniformModerate.const {c : ℕ → ℝ} (hc : Moderate ρ c) :
    UniformModerate ρ (fun j (_ : ι j) => c j) := by
  obtain ⟨k,hk⟩ := hc
  exact ⟨fun j => |c j|,⟨k,by simpa only [abs_abs] using hk⟩,fun _ _ => le_rfl⟩

theorem UniformModerate.mul (hu : UniformModerate ρ u) (hv : UniformModerate ρ v)
    (hρ : IsScale ρ) : UniformModerate ρ (fun j i => u j i * v j i) := by
  obtain ⟨a,ha,hu⟩ := hu
  obtain ⟨b,hb,hv⟩ := hv
  refine ⟨_,ha.mul hb hρ,?_⟩
  intro j i
  rw [abs_mul]
  exact mul_le_mul (hu j i) (hv j i) (abs_nonneg _) ((abs_nonneg _).trans (hu j i))

theorem UniformModerate.sqrt (hu : UniformModerate ρ u) (hρ : IsScale ρ) :
    UniformModerate ρ (fun j i => Real.sqrt (u j i)) := by
  obtain ⟨b,hb,hu⟩ := hu
  refine ⟨_,hb.sqrt hρ,?_⟩
  intro j i
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hu j i))

theorem moderate_sum_fixed {A : Type} (hρ : IsScale ρ) (s : Finset A) (f : ℕ → A → ℝ)
    (h : ∀ a, Moderate ρ (fun j => f j a)) : Moderate ρ (fun j => ∑ a ∈ s, f j a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using moderate_const hρ 0
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih hρ

theorem uniformModerate_sum_le {A : Type} [Fintype A] (hρ : IsScale ρ)
    (f : (j : ℕ) → ι j → A → ℝ)
    (hf : ∀ a, UniformModerate ρ (fun j i => f j i a))
    (hle : ∀ j i, |u j i| ≤ ∑ a, f j i a) : UniformModerate ρ u := by
  choose b hb h using hf
  exact ⟨_,moderate_sum_fixed hρ Finset.univ (fun j a => b a j) hb,
    fun j i => (hle j i).trans (Finset.sum_le_sum fun a _ => (le_abs_self _).trans (h a j i))⟩

theorem UniformModerate.norm_sum {A : Type} [Fintype A] (hρ : IsScale ρ)
    (f : (j : ℕ) → ι j → A → ℂ)
    (hf : ∀ a, UniformModerate ρ (fun j i => ‖f j i a‖)) :
    UniformModerate ρ (fun j i => ‖∑ a, f j i a‖) := by
  refine uniformModerate_sum_le hρ (fun j i a => ‖f j i a‖) hf ?_
  intro j i
  rw [abs_of_nonneg (norm_nonneg _)]
  exact norm_sum_le _ _

variable {r : ℕ} {H α κ : Type} [Fintype H] [Fintype α] [Fintype κ]

omit [Fintype H] [Fintype α] in
theorem uniform_primaryEval [DecidableEq α] (hρ : IsScale ρ)
    (lam : ℕ → H → κ → ℂ) (c : (j : ℕ) → ι j → α → κ → ℂ)
    (hl : ∀ h l, Moderate ρ (fun j => ‖lam j h l‖))
    (hc : ∀ a l, UniformModerate ρ (fun j i => ‖c j i a l‖)) (a₀ : α) (h : H) (a : α) :
    UniformModerate ρ (fun j i => ‖primaryEval (lam j) (c j i) a₀ h a‖) := by
  by_cases ha : a = a₀
  · simpa only [ha,primaryEval_base] using
      (UniformModerate.const (ι := ι) (moderate_const hρ ‖(1:ℂ)‖))
  simp only [primaryEval,ite_eq_right ha]
  apply UniformModerate.norm_sum hρ (fun j i l => c j i a l * lam j h l)
  intro l
  simp only [norm_mul]
  exact (hc a l).mul (UniformModerate.const (hl h l)) hρ

omit [Fintype H] in
theorem uniform_primaryScale (hρ : IsScale ρ) (m : (j : ℕ) → ι j → H → α → ℂ)
    (hm : ∀ h a, UniformModerate ρ (fun j i => ‖m j i h a‖)) (h : H) :
    UniformModerate ρ (fun j i => primaryScale (m j i) h) := by
  apply UniformModerate.sqrt _ hρ
  refine uniformModerate_sum_le hρ (fun j i a => ‖m j i h a‖^2) ?_ ?_
  · intro a
    simp only [pow_two]
    exact (hm h a).mul (hm h a) hρ
  intro j i
  exact (abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)).le

theorem uniform_primaryCombination (hρ : IsScale ρ)
    (P : ℕ → H → Matrix (Fin r) (Fin r) ℂ) (z : (j : ℕ) → ι j → H → ℂ)
    (hp : ∀ h i k, Moderate ρ (fun j => ‖P j h i k‖))
    (hz : ∀ h, UniformModerate ρ (fun j i => ‖z j i h‖)) (b t : Fin r) :
    UniformModerate ρ (fun j i => ‖primaryCombination (P j) (z j i) b t‖) := by
  simp only [primaryCombination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply UniformModerate.norm_sum hρ (fun j i h => z j i h * P j h b t)
  intro h
  simp only [norm_mul]
  exact (hz h).mul (UniformModerate.const (hp h b t)) hρ

/-- Both changes of scale are moderate, uniformly in the site even
when its index type grows with j. -/
theorem uniform_normalization [DecidableEq α] (hρ : IsScale ρ)
    (P : ℕ → H → Matrix (Fin r) (Fin r) ℂ)
    (lam : ℕ → H → κ → ℂ) (c : (j : ℕ) → ι j → α → κ → ℂ)
    (hp : ∀ h i k, Moderate ρ (fun j => ‖P j h i k‖))
    (hl : ∀ h l, Moderate ρ (fun j => ‖lam j h l‖))
    (hc : ∀ a l, UniformModerate ρ (fun j i => ‖c j i a l‖)) (a₀ : α) :
    let m := fun j i => primaryEval (lam j) (c j i) a₀
    (∀ h, UniformModerate ρ (fun j i => primaryScale (m j i) h)) ∧
    (∀ b t, UniformModerate ρ (fun j i => ‖primaryD (P j) (m j i) b t‖)) ∧
    (∀ b t, UniformModerate ρ (fun j i => ‖primaryInvD (P j) (m j i) b t‖)) := by
  intro m
  have hs := uniform_primaryScale hρ m (uniform_primaryEval hρ lam c hl hc a₀)
  have hg (j i h) : 1 ≤ primaryScale (m j i) h :=
    primaryScale_ge_one a₀ (primaryEval_base _ _ _) h
  refine ⟨hs,uniform_primaryCombination hρ P (fun j i h => (primaryScale (m j i) h : ℂ)⁻¹)
    hp ?_,uniform_primaryCombination hρ P (fun j i h => (primaryScale (m j i) h : ℂ)) hp ?_⟩
  · intro h
    refine ⟨_,moderate_const hρ 1,?_⟩
    intro j i
    rw [abs_of_nonneg (norm_nonneg _),norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans (hg j i h))]
    exact inv_le_one_of_one_le₀ (hg j i h)
  intro h
  obtain ⟨b,hb,he⟩ := hs h
  refine ⟨b,hb,?_⟩
  intro j i
  simpa only [abs_of_nonneg (norm_nonneg _),Complex.norm_real,Real.norm_eq_abs,abs_abs] using he j i

end SimApprox
end
end

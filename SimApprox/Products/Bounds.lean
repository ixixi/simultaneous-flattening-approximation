module

public import SimApprox.Products.Expansion
import Mathlib.Data.Nat.Choose.Bounds

/-! # Counting the exceptional positions and telescoping perturbations

There are exactly d choose k choices of the k centered sites. In the
bound each such choice costs at most C for the projected identity and
C for each centered site. The difference bound allows one error at
each of the d sites and one in the projection itself.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products

variable {r d : ℕ} {α : Type} [Fintype α] {C δ : ℝ}

/-- Local hypotheses on a single primary component. -/
structure Bounds (P : Mat r) (w : Fin d → α → ℂ) (N : Fin d → α → Mat r) (C : ℝ) : Prop where
  one : 1 ≤ C
  proj : √(matrixSqF P) ≤ C
  unit : ∀ i, vecNorm (w i) = 1
  centered : ∀ i, arrayNorm (N i) ≤ C

/-- All comparisons use the full local Euclidean or Frobenius norm. -/
structure Change (P P' : Mat r) (w w' : Fin d → α → ℂ) (N N' : Fin d → α → Mat r)
    (δ : ℝ) : Prop where
  proj : √(matrixSqF (P-P')) ≤ δ
  weight : ∀ i, vecNorm (w i - w' i) ≤ δ
  centered : ∀ i, arrayNorm (N i - N' i) ≤ δ

def degreeBound (d k : ℕ) (C : ℝ) : ℝ := d.choose k * C ^ (k+1)

def componentBound (d r : ℕ) (C : ℝ) : ℝ := ∑ k ∈ Finset.range r, degreeBound d k C

def errorFactor (d : ℕ) (δ : ℝ) := ((d : ℝ) + 1) * δ

theorem degreeBound_nonneg (hc : 1 ≤ C) (d k : ℕ) : 0 ≤ degreeBound d k C :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hc) _)

theorem degreeBound_succ (d k : ℕ) (C : ℝ) :
    degreeBound (d+1) (k+1) C = degreeBound d (k+1) C + C * degreeBound d k C := by
  unfold degreeBound
  rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ C (k+1)]
  ring

theorem componentBound_le (hc : 1 ≤ C) (d r : ℕ) :
    componentBound d r C ≤ (r : ℝ) * (((d : ℝ) + 1) ^ r * C ^ r) := by
  have he (k) (hk : k ∈ Finset.range r) :
      degreeBound d k C ≤ ((d : ℝ) + 1) ^ r * C ^ r := by
    have hkr := Finset.mem_range.mp hk
    have hb : (d.choose k : ℝ) ≤ (d : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow d k
    refine mul_le_mul (hb.trans ?_) (pow_le_pow_right₀ hc hkr)
      (pow_nonneg (zero_le_one.trans hc) _) (by positivity)
    exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) k).trans
      (pow_le_pow_right₀ (by simp) hkr.le)
  simpa [componentBound] using Finset.sum_le_card_nsmul _ _ _ he

section Tail

variable {P P' : Mat r} {w w' : Fin (d+1) → α → ℂ} {N N' : Fin (d+1) → α → Mat r}

theorem Bounds.tail (h : Bounds P w N C) : Bounds P (rest w) (rest N) C :=
  ⟨h.one,h.proj,fun i => h.unit i.succ, fun i => h.centered i.succ⟩

theorem Change.tail (h : Change P P' w w' N N' δ) :
    Change P P' (rest w) (rest w') (rest N) (rest N') δ :=
  ⟨h.proj,fun i => h.weight i.succ,fun i => h.centered i.succ⟩

end Tail

variable {P P' : Mat r} {w w' : Fin d → α → ℂ} {N N' : Fin d → α → Mat r}

theorem degree_norm_le (h : Bounds P w N C) (k : ℕ) :
    arrayNorm (degree P w N k) ≤ degreeBound d k C := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => simpa [degree,degreeBound] using h.proj
    | succ k => simp [degree,degreeBound]
  | succ d ih =>
    cases k with
    | zero =>
      rw [degree,arrayNorm_consScalar,h.unit,one_mul]
      simpa [degreeBound] using ih h.tail 0
    | succ k =>
      rw [degree,degreeBound_succ]
      apply (arrayNorm_add_le _ _).trans
      rw [arrayNorm_consScalar,h.unit,one_mul]
      exact add_le_add (ih h.tail _) ((arrayNorm_consMul _ _).trans
        (mul_le_mul (h.centered 0) (ih h.tail _) (arrayNorm_nonneg _) (zero_le_one.trans h.one)))

private theorem error_step {x y b a E : ℝ} (d : ℕ) (hc : 1 ≤ C) (ha : a ≤ C) (hb : b ≤ δ)
    (hx : x ≤ errorFactor d δ * E) (hy : y ≤ E) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hb0 : 0 ≤ b) :
    a * x + b * y ≤ errorFactor (d+1) δ * (C * E) := by
  have hd := hb0.trans hb
  have he := hy0.trans hy
  calc
    _ ≤ C * (errorFactor d δ * E) + δ * E :=
      add_le_add (mul_le_mul ha hx hx0 (zero_le_one.trans hc)) (mul_le_mul hb hy hy0 hd)
    _ ≤ C * (errorFactor d δ * E) + C * (δ * E) :=
      add_le_add le_rfl (le_mul_of_one_le_left (mul_nonneg hd he) hc)
    _ = _ := by unfold errorFactor; push_cast; ring

/-- For each homogeneous degree, change one site or the projection at a time. -/
theorem degree_change_le (h : Bounds P w N C) (h' : Bounds P' w' N' C)
    (hc : Change P P' w w' N N' δ) (k : ℕ) :
    arrayNorm (degree P w N k - degree P' w' N' k) ≤
      errorFactor d δ * degreeBound d k C := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero =>
      change arrayNorm (fun _ : Fin 0 → α => P - P') ≤ _
      rw [arrayNorm_empty]
      simpa [degreeBound,errorFactor] using hc.proj.trans
        (le_mul_of_one_le_right ((Real.sqrt_nonneg _).trans hc.proj) h.one)
    | succ k => simp [degree,degreeBound]
  | succ d ih =>
    have hw (j : ℕ) :
        arrayNorm (consScalar (w 0) (degree P (rest w) (rest N) j) -
          consScalar (w' 0) (degree P' (rest w') (rest N') j)) ≤
          errorFactor (d+1) δ * degreeBound d j C := by
      apply (arrayNorm_consScalar_sub _ _ _ _).trans
      have hl := error_step d (le_refl 1) (h.unit 0).le (hc.weight 0) (ih h.tail h'.tail hc.tail j)
        (degree_norm_le h'.tail j) (arrayNorm_nonneg _) (arrayNorm_nonneg _) (vecNorm_nonneg _)
      rwa [one_mul] at hl
    cases k with
    | zero =>
      rw [degree,degree]
      simpa [degreeBound] using hw 0
    | succ k =>
      rw [degree,degree,add_sub_add_comm,degreeBound_succ,mul_add]
      apply (arrayNorm_add_le _ _).trans
      refine add_le_add (hw _) ((arrayNorm_consMul_sub _ _ _ _).trans ?_)
      exact error_step d h.one (h.centered 0) (hc.centered 0) (ih h.tail h'.tail hc.tail k)
        (degree_norm_le h'.tail k) (arrayNorm_nonneg _) (arrayNorm_nonneg _) (arrayNorm_nonneg _)

variable {B B' : Fin d → α → Mat r}

theorem component_norm_le (hr : 0 < r) (h : Component B P w N) (hb : Bounds P w N C) :
    arrayNorm (componentProduct B P) ≤ componentBound d r C := by
  rw [component_expansion hr h]
  exact (arrayNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => degree_norm_le hb k)

theorem component_change_le (hr : 0 < r) (h : Component B P w N) (h' : Component B' P' w' N')
    (hb : Bounds P w N C) (hb' : Bounds P' w' N' C) (hc : Change P P' w w' N N' δ) :
    arrayNorm (componentProduct B P - componentProduct B' P') ≤
      errorFactor d δ * componentBound d r C := by
  rw [component_expansion hr h,component_expansion hr h',← Finset.sum_sub_distrib,
    componentBound, Finset.mul_sum]
  exact (arrayNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => degree_change_le hb hb' hc k)

end SimApprox.Products
end
end

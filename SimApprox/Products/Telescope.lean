module

public import SimApprox.Products.Projection

/-! # Uniform operator bounds and the telescoping argument

After the first coordinate has been packed into the row index, a defect
on that coordinate is acted on by the full operator on the remaining
coordinates. Every defect therefore pays for one partial product only.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products.Sites

variable {r d m : ℕ} {E ι α H : Type} [Fintype E] [Fintype α] [Fintype H]
  {F : Sites ι α H r} {b c δ : ℝ}

theorem coefficient_le (X : (Fin d → α) → Rows E r) (e : Fin d → ι)
    (hc : arrayNorm (F.dual.block e) ≤ c) :
    frob (F.coefficient e X) ≤ rowNorm X * c :=
  (frob_contract _ _).trans (mul_le_mul_of_nonneg_left hc (rowNorm_nonneg _))

theorem project_le (X : (Fin d → α) → Rows E r) (e : Fin d → ι)
    (hb : arrayNorm (F.block e) ≤ b) (hc : arrayNorm (F.dual.block e) ≤ c) :
    rowNorm (F.project e X) ≤ rowNorm X * c * b :=
  (rowNorm_restore (F.coefficient e X) _).trans
    (mul_le_mul (coefficient_le X e hc) hb (arrayNorm_nonneg _)
      (mul_nonneg (rowNorm_nonneg _) ((arrayNorm_nonneg _).trans hc)))

omit [Fintype E] in
theorem project_empty (e : Fin 0 → ι) (X : (Fin 0 → α) → Rows E r) :
    F.project e X = X := by
  funext a
  simp only [project,coefficient,contractRows,block,longProduct,List.ofFn_zero,List.prod_nil,
    Matrix.mul_one]
  rw [Fintype.sum_unique]
  exact congrArg X (Subsingleton.elim _ _)

variable [DecidableEq H]

/-- Total error in all rows and all labels, uniform in the row index type.
The hypotheses bound all subproducts of the original and dual sites. -/
theorem Commuting.telescope (hf : F.Commuting)
    (hb : ∀ k, k ≤ m → ∀ u : Fin k → ι, arrayNorm (F.block u) ≤ b)
    (hc : ∀ k, k ≤ m → ∀ u : Fin k → ι, arrayNorm (F.dual.block u) ≤ c)
    (hd : d ≤ m) (e : Fin d → ι) (X : (Fin d → α) → Rows E r)
    (hl : ∀ i, rowNorm (X - F.projectAt e i X) ≤ δ) :
    rowNorm (X - F.project e X) ≤ d * (δ * c * b) := by
  induction d generalizing E with
  | zero => simp [project_empty,rowNorm,matrixSqF]
  | succ d ih =>
    have ht := (Nat.le_succ d).trans hd
    have hx (i : Fin d) : rowNorm (pack X - F.projectAt (rest e) i (pack X)) ≤ δ := by
      rw [← F.pack_projectAt]
      change rowNorm (pack (X - F.projectAt e i.succ X)) ≤ _
      rw [rowNorm_pack]
      exact hl i.succ
    have hy := ih ht (rest e) (pack X) hx
    have h₁ := hb d ht (rest e)
    have h₂ := hc d ht (rest e)
    have hz : rowNorm (F.project (rest e) (pack X) -
        F.project (rest e) (pack (F.projectAt e 0 X))) ≤ δ * c * b := by
      rw [← project_sub]
      change rowNorm (F.project (rest e) (pack (X - F.projectAt e 0 X))) ≤ _
      apply (project_le _ _ h₁ h₂).trans
      rw [rowNorm_pack]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hl 0)
        ((arrayNorm_nonneg _).trans h₂)) ((arrayNorm_nonneg _).trans h₁)
    rw [← rowNorm_pack, Nat.cast_succ, add_mul, one_mul]
    change rowNorm (pack X - pack (F.project e X)) ≤ _
    rw [hf.pack_project e]
    exact (rowNorm_triangle _ _ _).trans (add_le_add hy hz)

/-- Explicit constants for the coefficient and the defect of the product model. -/
theorem Commuting.simultaneous (hf : F.Commuting) {C : ℝ} (hr : 0 < r) (hb : F.Bounded C)
    (hd : d ≤ m) (e : Fin d → ι) (X : (Fin d → α) → Rows E r)
    (hl : ∀ i, rowNorm (X - F.projectAt e i X) ≤ δ) :
    let b := bound (Fintype.card H) r m C
    let c := bound (Fintype.card H) r m (inverseBound r C)
    frob (F.coefficient e X) ≤ rowNorm X * c ∧
      rowNorm (X - fun a => F.coefficient e X * F.block e a) ≤ d * (δ * c * b) := by
  have hu := hf.toValid.dual_bounded hb
  exact ⟨coefficient_le X e (block_norm_le hr hf.dual_valid.toValid hu hd e),
    hf.telescope (fun _ h u => block_norm_le hr hf.toValid hb h u)
      (fun _ h u => block_norm_le hr hf.dual_valid.toValid hu h u) hd e X hl⟩

end SimApprox.Products.Sites
end
end

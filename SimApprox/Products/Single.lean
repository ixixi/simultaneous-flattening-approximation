module

public import SimApprox.Products.Telescope

/-! # Projection at one site

Exchanging an input label with the output label is a permutation of summands.
This gives the one-site bound without a factor depending on the number of
remaining label assignments.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products
open Matrix

variable {d r : ℕ} {E ι α H κ : Type} [Fintype α]

private theorem swap_label_sum (i : Fin d) (u : (Fin d → α) → ℝ) (v : α → ℝ) :
    ∑ a, (∑ x, u (Function.update a i x)) * v (a i) = (∑ a, u a) * ∑ x, v x := by
  let sw (p : (Fin d → α) × α) := (Function.update p.1 i p.2,p.1 i)
  have hi : Function.Involutive sw := by
    rintro ⟨a,x⟩
    simp [sw,Function.update_idem]
  have h := Equiv.sum_comp (Function.Involutive.toPerm sw hi) (fun p => u p.1 * v p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact h

namespace Sites

variable {F : Sites ι α H r}

theorem single_block (F : Sites ι α H r) (i : ι) :
    arrayNorm (F.block (fun _ : Fin 1 => i)) = arrayNorm (F.B i) := by
  unfold arrayNorm
  rw [← (Equiv.funUnique (Fin 1) α).sum_comp (fun a => matrixSqF (F.B i a))]
  simp only [block,longProduct,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,
    Matrix.mul_one]
  rfl

variable [Fintype H] [Fintype E]

theorem projectAt_le (F : Sites ι α H r) (e : Fin d → ι) (i : Fin d)
    (X : (Fin d → α) → Rows E r) :
    rowNorm (F.projectAt e i X) ≤
      rowNorm X * arrayNorm (F.dual.B (e i)) * arrayNorm (F.B (e i)) := by
  let Y (a : Fin d → α) (x : α) := X (Function.update a i x)
  let U := F.dual.B (e i)
  let V := F.B (e i)
  have h (a : Fin d → α) : matrixSqF (F.projectAt e i X a) ≤
      (∑ x, matrixSqF (Y a x)) * matrixSqF (V (a i)) * arrayNorm U ^ 2 := by
    have h₀ := (frob_mul (contractRows (Y a) U) (V (a i))).trans
      (mul_le_mul_of_nonneg_right (frob_contract _ _) (frob_nonneg _))
    have h₁ := pow_le_pow_left₀ (frob_nonneg _) h₀ 2
    rw [frob_sq,mul_pow,mul_pow,rowNorm_sq,frob_sq,mul_right_comm] at h₁
    exact h₁
  apply (sq_le_sq₀ (rowNorm_nonneg _) (mul_nonneg
    (mul_nonneg (rowNorm_nonneg _) (arrayNorm_nonneg _)) (arrayNorm_nonneg _))).mp
  rw [rowNorm_sq,mul_pow,mul_pow,rowNorm_sq,arrayNorm_sq (F.B (e i))]
  apply (Finset.sum_le_sum (fun a _ => h a)).trans
  rw [← Finset.sum_mul,swap_label_sum i (fun a => matrixSqF (X a))
    (fun x => matrixSqF (V x)),mul_right_comm]

variable [DecidableEq H]

omit [Fintype E] in
theorem Commuting.projectAt_idempotent (hf : F.Commuting) (e : Fin d → ι) (i : Fin d)
    (X : (Fin d → α) → Rows E r) :
    F.projectAt e i (F.projectAt e i X) = F.projectAt e i X := by
  apply hf.projectAt_fixes
  intro a
  refine ⟨∑ x, X (Function.update a i x) * F.dual.B (e i) x, fun b => ?_⟩
  simp only [projectAt,Function.update_idem,Function.update_self]

omit [Fintype E] in
theorem Commuting.projectAt_commute (hf : F.Commuting) (e : Fin d → ι) (i j : Fin d)
    (X : (Fin d → α) → Rows E r) :
    F.projectAt e i (F.projectAt e j X) = F.projectAt e j (F.projectAt e i X) := by
  by_cases hij : i = j
  · rw [hij]
  funext a
  simp only [projectAt, Matrix.sum_mul, Matrix.mul_assoc,Function.update_of_ne hij,
    Function.update_of_ne (Ne.symm hij)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [Function.update_comm hij,← Matrix.mul_assoc (F.dual.B (e j) y),
    ← Matrix.mul_assoc (F.dual.B (e i) x) (F.B (e i) (a i)) (F.dual.B (e j) y * _)]
  exact congrArg (X _ * ·) (((hf.dual_valid.pair _ _ _ _).mul_right
    (hf.b_dual _ _ _ _).symm).mul_left ((hf.b_dual _ _ _ _).mul_right
      (hf.pair _ _ _ _))).eq

theorem Commuting.projectAt_defect_le (hf : F.Commuting) (e : Fin d → ι) (i : Fin d)
    (X Y : (Fin d → α) → Rows E r)
    (hy : ∀ a, ∃ C : Rows E r, ∀ x, Y (Function.update a i x) = C * F.B (e i) x)
    {δ b c : ℝ} (hd : rowNorm (X-Y) ≤ δ)
    (hb : arrayNorm (F.B (e i)) ≤ b) (hc : arrayNorm (F.dual.B (e i)) ≤ c) :
    rowNorm (X - F.projectAt e i X) ≤ δ + δ * c * b := by
  apply (rowNorm_triangle _ Y _).trans
  apply add_le_add hd
  have h : Y - F.projectAt e i X = F.projectAt e i (Y-X) := by
    rw [projectAt_sub,hf.projectAt_fixes e i Y hy]
  rw [h]
  apply (F.projectAt_le _ _ _).trans
  have he : rowNorm (Y-X) = rowNorm (X-Y) := by
    simp only [rowNorm,matrixSqF,Pi.sub_apply,Matrix.sub_apply,norm_sub_rev]
  rw [he]
  exact mul_le_mul (mul_le_mul hd hc (arrayNorm_nonneg _) ((rowNorm_nonneg _).trans hd))
    hb (arrayNorm_nonneg _) (mul_nonneg ((rowNorm_nonneg _).trans hd)
      ((arrayNorm_nonneg _).trans hc))

end Sites

variable [Fintype H] [DecidableEq H] [Fintype κ] [DecidableEq α]
  {T : κ → Mat r} {lam : H → κ → ℂ} {P : H → Mat r}

theorem normalized_rows (hl : Laws T lam P) (c : ι → α → κ → ℂ) (a₀ : α) (i : ι)
    (Y : α → Rows E r) (hY : ∃ C : Rows E r, ∀ x, Y x = C * primarySlice T (c i) a₀ x) :
    ∃ C : Rows E r, ∀ x, Y x = C * (normalizedSites T lam P c a₀).B i x := by
  obtain ⟨C,hC⟩ := hY
  let m := primaryEval lam (c i) a₀
  refine ⟨C * primaryInvD P m,fun x => ?_⟩
  let M := primarySlice T (c i) a₀ x
  have hp (h) : Commute (P h) M := by
    apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute (primarySlice_mem T (c i) a₀ x)
    rintro _ ⟨l,rfl⟩
    exact hl.comm h l
  have hi : Commute (primaryInvD P m) M := Commute.sum_left _ _ _ fun h _ =>
    (hp h).smul_left _
  rw [hC]
  change C * M = C * primaryInvD P m * (M * primaryD P m)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ M, hi.eq, Matrix.mul_assoc M,
    primaryInvD_mul hl.mul hl.sum a₀ (primaryEval_base _ _ _), Matrix.mul_one]

end SimApprox.Products
end
end

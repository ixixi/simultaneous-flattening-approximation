module

public import SimApprox.Products.Fitted
public import SimApprox.Products.Joint

/-! # Component formulas for the oblique projections

The dual-site notation used in the norm estimates agrees with the primary
component sums. The simultaneous operator is exactly the ordered composition
of the separate one-site projections, including the empty composition.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products.Sites
open scoped ComplexConjugate

variable {d r : ℕ} {ι α H E : Type} [Fintype H] [Fintype α] {F : Sites ι α H r}

theorem coefficient_empty (F : Sites ι α H r) (e : Fin 0 → ι)
    (X : (Fin 0 → α) → Rows E r) (a : Fin 0 → α) :
    F.coefficient e X = X a := by
  simpa only [project,block,longProduct,List.ofFn_zero,List.prod_nil,Matrix.mul_one] using
    congrFun (project_empty (F := F) e X) a

private theorem pack_steps (e : Fin (d+1) → ι) (l : List (Fin d))
    (X : (Fin (d+1) → α) → Rows E r) :
    pack ((l.map Fin.succ).foldl (fun Y i => F.projectAt e i Y) X) =
      l.foldl (fun Y i => F.projectAt (rest e) i Y) (pack X) := by
  induction l generalizing X with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.foldl_cons,ih,pack_projectAt]

variable [DecidableEq H]

theorem Commuting.project_steps (hf : F.Commuting) (e : Fin d → ι)
    (X : (Fin d → α) → Rows E r) :
    F.project e X = (List.finRange d).foldl (fun Y i => F.projectAt e i Y) X := by
  induction d generalizing E with
  | zero => rw [List.finRange_zero,List.foldl_nil,project_empty]
  | succ d ih =>
    have hinj : Function.Injective
        (pack (d := d) (α := α) (E := E) (r := r)) := by
      intro V W h
      funext a
      obtain ⟨⟨x,b⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (d+1) => α)).surjective a
      exact congrArg (pick x) (congrFun h b)
    apply hinj
    rw [hf.pack_project,List.finRange_succ,List.foldl_cons,pack_steps,ih]

/-- The displayed one-site operator of the simultaneous slice lemma. -/
theorem Commuting.projectAt_formula (hf : F.Commuting) (e : Fin d → ι) (i : Fin d)
    (X : (Fin d → α) → Rows E r) (a : Fin d → α) :
    F.projectAt e i X a =
      ∑ h, (∑ b, conj (F.w h (e i) b) • X (Function.update a i b)) *
        F.invJ h (e i) * F.B (e i) (a i) * F.P h := by
  have he (h) : F.invJ h (e i) * (F.B (e i) (a i) * F.P h) =
      F.invJ h (e i) * F.B (e i) (a i) := by
    rw [← (hf.comm h _ _).eq,← Matrix.mul_assoc,hf.toValid.invJ_right]
  simp only [projectAt,dual,inverseSites,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,he]
  rw [Finset.sum_comm]

/-- At a fixed component the scalar weight and the matrix product separate.
The rightmost projection is the identity of the component at length zero. -/
theorem Commuting.dual_block_component (hf : F.Commuting) (e : Fin d → ι)
    (a : Fin d → α) (h : H) :
    F.dual.block e a * F.P h = conj (F.characterBlock e h a) •
      ((List.ofFn fun i => F.invJ h (e i)).prod * F.P h) := by
  induction d with
  | zero => simp [block,longProduct,characterBlock]
  | succ d ih =>
    let B := F.dual.B (e 0) (a 0)
    let R := F.dual.block (rest e) (rest a)
    have he : F.dual.block e a = B * R := by
      simp only [block,longProduct,B,R,rest,List.ofFn_succ,List.prod_cons]
    have hc : Commute (F.P h) R := by
      apply Commute.list_prod_right
      intro M hM
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hM
      exact hf.dual_valid.comm h _ _
    have hp : B * R * F.P h = B * F.P h * (R * F.P h) := by
      rw [Matrix.mul_assoc B (F.P h),← Matrix.mul_assoc (F.P h),hc.eq,Matrix.mul_assoc R,
        hf.idem,Matrix.mul_assoc]
    have hb : B * F.P h = conj (F.w h (e 0) (a 0)) • F.invJ h (e 0) :=
      hf.inverseSites_mul_proj _ _ _ _
    have hw : F.characterBlock e h a =
        F.w h (e 0) (a 0) * F.characterBlock (rest e) h (rest a) := by
      simp only [characterBlock,Fin.prod_univ_succ,rest]
    rw [he,hp,hb,hw,map_mul,List.ofFn_succ,List.prod_cons]
    unfold R
    rw [ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_assoc]
    rfl

theorem Commuting.coefficient_component (hf : F.Commuting) (e : Fin d → ι)
    (X : (Fin d → α) → Rows E r) (h : H) :
    F.coefficient e X * F.P h = (∑ a, conj (F.characterBlock e h a) • X a) *
      ((List.ofFn fun i => F.invJ h (e i)).prod * F.P h) := by
  simp only [coefficient,contractRows,Matrix.sum_mul,Matrix.smul_mul,
    Matrix.mul_assoc,hf.dual_block_component,Matrix.mul_smul]

/-- The full coefficient is the sum of the componentwise contractions. -/
theorem Commuting.coefficient_formula (hf : F.Commuting) (e : Fin d → ι)
    (X : (Fin d → α) → Rows E r) :
    F.coefficient e X = ∑ h, (∑ a, conj (F.characterBlock e h a) • X a) *
      ((List.ofFn fun i => F.invJ h (e i)).prod * F.P h) := by
  simp only [← hf.coefficient_component,← Matrix.mul_sum,hf.sum,Matrix.mul_one]

omit [DecidableEq H] in
theorem Valid.component_contraction_le [Fintype E] (hf : F.Valid) (e : Fin d → ι)
    (X : (Fin d → α) → Rows E r) (h : H) :
    frob (∑ a, conj (F.characterBlock e h a) • X a) ≤ rowNorm X := by
  apply (frob_scalar_contraction _ _).trans
  simp only [vecNorm,RCLike.norm_conj,hf.character_unit,Real.sqrt_one,one_mul,le_refl]

end SimApprox.Products.Sites
end
end

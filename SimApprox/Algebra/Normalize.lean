module

public import SimApprox.Algebra.Separate
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Normalization of the primary components (Section 5, equation (7))

Fix one physical site. The family of slices is indexed by α, and a₀
is its identity slice. The projections resolve the identity algebraically.
Self-adjointness of individual projections is never required.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix
open scoped ComplexConjugate

variable {r : ℕ} {H α κ : Type} [Fintype α]

/-- Euclidean length of the vector of component evaluations. -/
def primaryScale (m : H → α → ℂ) (h : H) : ℝ := √(∑ a, ‖m h a‖ ^ 2)

/-- Normalized scalar coefficients on a component. -/
def primaryWeight (m : H → α → ℂ) (h : H) (a : α) : ℂ :=
  (primaryScale m h : ℂ)⁻¹ * m h a

theorem primaryScale_sq (m : H → α → ℂ) (h : H) :
    primaryScale m h ^ 2 = ∑ a, ‖m h a‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem primaryScale_ge_one {m : H → α → ℂ} (a₀ : α) (hm : ∀ h, m h a₀ = 1) (h : H) :
    1 ≤ primaryScale m h := by
  have he := Finset.single_le_sum (f := fun a => ‖m h a‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a₀)
  apply Real.le_sqrt_of_sq_le
  simpa [hm h] using he

theorem primaryWeight_unit {m : H → α → ℂ} (a₀ : α) (hm : ∀ h, m h a₀ = 1) (h : H) :
    ∑ a, ‖primaryWeight m h a‖ ^ 2 = 1 := by
  have hs := zero_lt_one.trans_le (primaryScale_ge_one a₀ hm h)
  simp only [primaryWeight,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hs,mul_pow,← Finset.mul_sum,← primaryScale_sq,inv_pow]
  exact inv_mul_cancel₀ (pow_ne_zero 2 hs.ne')

variable [Fintype H]

/-- A linear combination of the primary projections. -/
def primaryCombination (P : H → Matrix (Fin r) (Fin r) ℂ) (c : H → ℂ) :=
  ∑ h, c h • P h

/-- The normalizing matrix D. -/
def primaryD (P : H → Matrix (Fin r) (Fin r) ℂ) (m : H → α → ℂ) :=
  primaryCombination P fun h => (primaryScale m h : ℂ)⁻¹

/-- Explicit inverse of D. -/
def primaryInvD (P : H → Matrix (Fin r) (Fin r) ℂ) (m : H → α → ℂ) :=
  primaryCombination P fun h => (primaryScale m h : ℂ)

/-- A normalized slice. -/
def primaryB (P : H → Matrix (Fin r) (Fin r) ℂ) (m : H → α → ℂ)
    (M : α → Matrix (Fin r) (Fin r) ℂ) (a : α) :=
  M a * primaryD P m

/-- Centered contribution on component h. -/
def primaryN (P : H → Matrix (Fin r) (Fin r) ℂ) (m : H → α → ℂ)
    (M : α → Matrix (Fin r) (Fin r) ℂ) (a : α) (h : H) :=
  (primaryScale m h : ℂ)⁻¹ • ((M a - m h a • 1) * P h)

variable {P : H → Matrix (Fin r) (Fin r) ℂ} {m : H → α → ℂ}

section Orthogonal
variable [DecidableEq H]
variable (hPP : ∀ h j, P h * P j = if h = j then P h else 0)

include hPP

theorem primaryCombination_mul_proj (c : H → ℂ) (h : H) :
    primaryCombination P c * P h = c h • P h := by
  rw [primaryCombination,Finset.sum_mul]
  simp [hPP,smul_ite]

theorem proj_mul_primaryCombination (c : H → ℂ) (h : H) :
    P h * primaryCombination P c = c h • P h := by
  rw [primaryCombination,Finset.mul_sum]
  simp [hPP,smul_ite]

theorem primaryCombination_mul (c e : H → ℂ) :
    primaryCombination P c * primaryCombination P e =
      primaryCombination P (fun h => c h * e h) := by
  unfold primaryCombination
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun h _ => by
    change (c h • P h) * primaryCombination P e = (c h * e h) • P h
    rw [smul_mul_assoc,proj_mul_primaryCombination hPP,smul_smul]

theorem primaryD_mul_inv (hP : ∑ h, P h = 1) (a₀ : α) (hm : ∀ h, m h a₀ = 1) :
    primaryD P m * primaryInvD P m = 1 := by
  have hs (h) : (primaryScale m h : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (primaryScale_ge_one a₀ hm h)).ne'
  rw [primaryD,primaryInvD,primaryCombination_mul hPP]
  simpa only [primaryCombination,inv_mul_cancel₀ (hs _),one_smul] using hP

theorem primaryInvD_mul (hP : ∑ h, P h = 1) (a₀ : α) (hm : ∀ h, m h a₀ = 1) :
    primaryInvD P m * primaryD P m = 1 := by
  have hs (h) : (primaryScale m h : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (primaryScale_ge_one a₀ hm h)).ne'
  rw [primaryD,primaryInvD,primaryCombination_mul hPP]
  simpa only [primaryCombination,mul_inv_cancel₀ (hs _),one_smul] using hP

theorem primaryB_mul_proj (m : H → α → ℂ) (M : α → Matrix (Fin r) (Fin r) ℂ)
    (a : α) (h : H) :
    primaryB P m M a * P h = primaryWeight m h a • P h + primaryN P m M a h := by
  rw [primaryB,Matrix.mul_assoc,primaryD,primaryCombination_mul_proj hPP,
    primaryN,primaryWeight,mul_smul_comm,Matrix.sub_mul,smul_mul_assoc,Matrix.one_mul,
    smul_sub,smul_smul,add_sub_cancel]

end Orthogonal


section Algebra

variable {S : Subalgebra ℂ (Matrix (Fin r) (Fin r) ℂ)}

theorem primaryCombination_mem (hP : ∀ h, P h ∈ S) (c : H → ℂ) :
    primaryCombination P c ∈ S :=
  S.sum_mem fun h _ => S.smul_mem (hP h) _

theorem primaryD_mem (hP : ∀ h, P h ∈ S) (m : H → α → ℂ) : primaryD P m ∈ S :=
  primaryCombination_mem hP _

theorem primaryInvD_mem (hP : ∀ h, P h ∈ S) (m : H → α → ℂ) : primaryInvD P m ∈ S :=
  primaryCombination_mem hP _

theorem primaryB_mem (hP : ∀ h, P h ∈ S) (m : H → α → ℂ)
    {M : α → Matrix (Fin r) (Fin r) ℂ} (hM : ∀ a, M a ∈ S) (a : α) :
    primaryB P m M a ∈ S :=
  S.mul_mem (hM a) (primaryD_mem hP m)

omit [Fintype H] in
theorem primaryN_mem (hP : ∀ h, P h ∈ S) (m : H → α → ℂ)
    {M : α → Matrix (Fin r) (Fin r) ℂ} (hM : ∀ a, M a ∈ S) (a : α) (h : H) :
    primaryN P m M a h ∈ S :=
  S.smul_mem (S.mul_mem (S.sub_mem (hM a) (S.smul_mem S.one_mem _)) (hP h)) _

end Algebra

section RealData
variable (σ : Equiv.Perm H)
    (hP : ∀ h, (P h).map (starRingEnd ℂ) = P (σ h))
    (hm : ∀ h a, conj (m h a) = m (σ h) a)

include hm in
omit [Fintype H] in
theorem primaryScale_conj (h : H) : primaryScale m (σ h) = primaryScale m h := by
  simp [primaryScale,← hm]

include hm in
omit [Fintype H] in
theorem primaryWeight_conj (h : H) (a : α) :
    conj (primaryWeight m h a) = primaryWeight m (σ h) a := by
  simp [primaryWeight,primaryScale_conj σ hm,hm]

include hP in
theorem primaryCombination_real {c : H → ℂ} (hc : ∀ h, conj (c h) = c (σ h)) :
    (primaryCombination P c).map (starRingEnd ℂ) = primaryCombination P c := by
  let starMap : Matrix (Fin r) (Fin r) ℂ →+* Matrix (Fin r) (Fin r) ℂ :=
    (starRingEnd ℂ).mapMatrix
  change starMap (primaryCombination P c) = _
  rw [primaryCombination,map_sum,← Equiv.sum_comp σ (fun h => c h • P h)]
  apply Finset.sum_congr rfl
  intro h _
  rw [show starMap (c h • P h) = conj (c h) • (P h).map (starRingEnd ℂ) from
      Matrix.map_smul' _ _ _ (map_mul _),hP,hc]

include hm hP in
theorem primaryD_real :
    (primaryD P m).map (starRingEnd ℂ) = primaryD P m := by
  apply primaryCombination_real σ hP
  intro h
  simp [primaryScale_conj σ hm]

include hm hP in
theorem primaryInvD_real :
    (primaryInvD P m).map (starRingEnd ℂ) = primaryInvD P m := by
  apply primaryCombination_real σ hP
  intro h
  simp [primaryScale_conj σ hm]

end RealData

section Slices

variable [DecidableEq α] [Fintype κ]
    (T : κ → Matrix (Fin r) (Fin r) ℂ) (lam : H → κ → ℂ) (c : α → κ → ℂ)

/-- The identity at a₀, and the prescribed linear combinations elsewhere. -/
def primarySlice (a₀ : α) (a : α) : Matrix (Fin r) (Fin r) ℂ :=
  if a = a₀ then 1 else ∑ l, c a l • T l

/-- Evaluation of the slice polynomial at the h-th joint diagonal vector. -/
def primaryEval (a₀ : α) (h : H) (a : α) : ℂ :=
  if a = a₀ then 1 else ∑ l, c a l * lam h l

omit [Fintype α] [Fintype H] in
theorem primaryEval_base (a₀ : α) (h : H) : primaryEval lam c a₀ h a₀ = 1 := by
  simp [primaryEval]

omit [Fintype α] in
theorem primarySlice_base (a₀ : α) : primarySlice T c a₀ a₀ = 1 := by
  simp [primarySlice]

omit [Fintype α] in
theorem primarySlice_mem (a₀ a : α) :
    primarySlice T c a₀ a ∈ Algebra.adjoin ℂ (Set.range T) := by
  let S := Algebra.adjoin ℂ (Set.range T)
  unfold primarySlice
  split
  · exact S.one_mem
  exact S.sum_mem fun l _ => S.smul_mem (Algebra.subset_adjoin ⟨l,rfl⟩) _

omit [Fintype α] [Fintype H] in
theorem primaryEval_diag (a₀ : α) (g : Fin r → H) (hT : ∀ l i, T l i i = lam (g i) l)
    (a : α) (i : Fin r) :
    primarySlice T c a₀ a i i = primaryEval lam c a₀ (g i) a := by
  unfold primarySlice primaryEval
  split
  · exact Matrix.one_apply_eq _
  simp [Matrix.sum_apply,hT]

omit [Fintype α] [Fintype H] in
theorem primaryEval_conj (a₀ : α) (σ : Equiv.Perm H)
    (hlam : ∀ h l, conj (lam h l) = lam (σ h) l)
    (hc : ∀ a l, conj (c a l) = c a l) (h : H) (a : α) :
    conj (primaryEval lam c a₀ h a) = primaryEval lam c a₀ (σ h) a := by
  unfold primaryEval
  split <;> simp [hlam,hc]

omit [Fintype α] in
theorem primarySlice_triangular (a₀ : α) (hT : ∀ l, (T l).BlockTriangular id) (a : α) :
    (primarySlice T c a₀ a).BlockTriangular id := by
  unfold primarySlice
  split
  · exact Matrix.blockTriangular_one
  intro i j hij
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun l _ => (hT l).smul (c a l) hij

end Slices

section Triangular

variable {M : α → Matrix (Fin r) (Fin r) ℂ} {g : Fin r → H} [DecidableEq H]

omit [Fintype H] in
/-- In triangular coordinates each normalized centered part is strictly
upper triangular. Its supported diagonal is killed by the subtraction. -/
theorem primaryN_strict (ht : ∀ a, (M a).BlockTriangular id)
    (hm : ∀ a i, M a i i = m (g i) a)
    (hu : ∀ h, (P h).BlockTriangular id)
    (hp : ∀ h i, P h i i = if g i = h then 1 else 0) (a : α) (h : H) :
    (primaryN P m M a h).StrictBlockTriangular id := by
  let A := M a - m h a • 1
  have ha : A.BlockTriangular id := (ht a).sub (Matrix.blockTriangular_one.smul _)
  have hn : (primaryN P m M a h).BlockTriangular id := (ha.mul (hu h)).smul _
  intro i j hij
  rcases (show j ≤ i from hij).eq_or_lt with he|he
  · subst j
    have hd : (A * P h) i i = A i i * P h i i :=
      congrFun (Matrix.BlockTriangular.diag_mul Function.injective_id ha (hu h)) i
    change ((primaryScale m h : ℂ)⁻¹ • (A * P h)) i i = 0
    rw [Matrix.smul_apply,hd,hp]
    by_cases hgi : g i = h
    · simp [A,hm,hgi]
    simp [hgi]
  exact hn he

/-- The centered factors may use different sites and different components.
A common triangular basis makes any product of length at least r vanish. -/
theorem primaryN_prod_zero {β : Type} (Z : β → Matrix (Fin r) (Fin r) ℂ)
    (hZ : ∀ i, (Z i).StrictBlockTriangular id) (L : List β) (hl : r ≤ L.length) :
    (L.map Z).prod = 0 := by
  apply strict_list_prod_zero _ _ (by simpa using hl)
  intro A hA
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
  exact hZ i

end Triangular

section Descent

/-- A real element of the complex algebra generated by real matrices belongs
to the real algebra generated by the same matrices. Both algebras are viewed
inside complex matrices. -/
theorem real_mem_adjoin {T : κ → Matrix (Fin r) (Fin r) ℂ}
    (hT : ∀ l i j, (T l i j).im = 0) {X : Matrix (Fin r) (Fin r) ℂ}
    (hx : X ∈ Algebra.adjoin ℂ (Set.range T)) (hr : X.map (starRingEnd ℂ) = X) :
    X ∈ Algebra.adjoin ℝ (Set.range T) := by
  let S := Algebra.adjoin ℝ (Set.range T)
  let C : Matrix (Fin r) (Fin r) ℂ →+* Matrix (Fin r) (Fin r) ℂ :=
    (starRingEnd ℂ).mapMatrix
  have hs (z : ℝ) : (z : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) ∈ S := by
    have he : (z : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) = z • 1 := by
      ext i j
      rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
    rw [he]
    exact S.smul_mem S.one_mem z
  have hex : ∃ u v : Matrix (Fin r) (Fin r) ℂ, u ∈ S ∧ v ∈ S ∧
      X = u + Complex.I • v ∧ C X = u + (-Complex.I) • v := by
    clear hr
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      obtain ⟨l,rfl⟩ := h
      have he : C (T l) = T l := by
        ext i j
        exact Complex.conj_eq_iff_im.mpr (hT l i j)
      exact ⟨T l,0,Algebra.subset_adjoin ⟨l,rfl⟩,S.zero_mem,by simp,by simp [he]⟩
    | algebraMap z =>
      refine ⟨(z.re : ℂ) • 1,(z.im : ℂ) • 1,hs _,hs _,?_,?_⟩
      · rw [Algebra.algebraMap_eq_smul_one,smul_smul,← add_smul,mul_comm Complex.I,
          Complex.re_add_im]
      rw [Algebra.algebraMap_eq_smul_one]
      have he : C (z • 1) = conj z • 1 := by
        unfold C
        rw [RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _),
          ← RingHom.mapMatrix_apply, map_one]
      rw [he,smul_smul,← add_smul,mul_comm (-Complex.I)]
      have hh := congrArg (starRingEnd ℂ) (Complex.re_add_im z)
      rw [map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I] at hh
      rw [hh]
    | add x y _ _ ix iy =>
      obtain ⟨u,v,hu,hv,ex,cx⟩ := ix
      obtain ⟨a,b,ha,hb,ey,cy⟩ := iy
      refine ⟨u+a,v+b,S.add_mem hu ha,S.add_mem hv hb,?_,?_⟩
      · rw [ex,ey,smul_add]
        abel
      rw [map_add,cx,cy,smul_add]
      abel
    | mul x y _ _ ix iy =>
      obtain ⟨u,v,hu,hv,ex,cx⟩ := ix
      obtain ⟨a,b,ha,hb,ey,cy⟩ := iy
      refine ⟨u*a-v*b,u*b+v*a,S.sub_mem (S.mul_mem hu ha) (S.mul_mem hv hb),
        S.add_mem (S.mul_mem hu hb) (S.mul_mem hv ha),?_,?_⟩
      · rw [ex,ey]
        simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
          smul_smul,Complex.I_mul_I,smul_add,neg_smul,one_smul]
        abel
      rw [map_mul,cx,cy]
      simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
        smul_smul,neg_mul_neg,Complex.I_mul_I,smul_add,neg_one_smul]
      abel
  obtain ⟨u,v,hu,_,ex,cx⟩ := hex
  have eq := cx.symm.trans ((show C X = X from hr).trans ex)
  rw [neg_smul,add_right_inj] at eq
  have hz : Complex.I • v = 0 := by
    ext i j
    exact neg_eq_self.mp (congrArg (fun A => A i j) eq)
  rw [ex,hz,add_zero]
  exact hu

end Descent

section PrimarySystem
variable [DecidableEq H] [Fintype κ] [DecidableEq α] {g : Fin r → H}
    {T : κ → Matrix (Fin r) (Fin r) ℂ} {lam : H → κ → ℂ}

/-- Equation (7) and membership in the generated algebra, for one fixed
site. The system, coefficients and choice of identity slice are arbitrary. -/
theorem IsPrimarySystem.normalize (hs : IsPrimarySystem g T lam P) (c : α → κ → ℂ) (a₀ : α) :
    let S := Algebra.adjoin ℂ (Set.range T)
    let m := primaryEval lam c a₀
    let M := primarySlice T c a₀
    let D := primaryD P m
    let E := primaryInvD P m
    (∀ h, 1 ≤ primaryScale m h) ∧
    (∀ h, ∑ a, ‖primaryWeight m h a‖ ^ 2 = 1) ∧
    D * E = 1 ∧ E * D = 1 ∧ D ∈ S ∧ E ∈ S ∧
    (∀ a, M a ∈ S ∧ primaryB P m M a ∈ S) ∧
    (∀ a h, primaryN P m M a h ∈ S ∧
      primaryB P m M a * P h = primaryWeight m h a • P h + primaryN P m M a h) := by
  obtain ⟨hP,_,_,_,_,hPP,h₁,_⟩ := hs
  have hm := primaryEval_base lam c a₀
  have hM := primarySlice_mem T c a₀
  exact ⟨primaryScale_ge_one a₀ hm,primaryWeight_unit a₀ hm,primaryD_mul_inv hPP h₁ a₀ hm,
    primaryInvD_mul hPP h₁ a₀ hm,primaryD_mem hP _,primaryInvD_mem hP _,
    fun a => ⟨hM a,primaryB_mem hP _ hM a⟩,fun a h =>
      ⟨primaryN_mem hP _ hM a h,primaryB_mul_proj hPP _ _ a h⟩⟩

/-- In triangular coordinates the centered parts in (7) are strictly
upper triangular and lie in the corresponding projected component. -/
theorem IsPrimarySystem.centered (hs : IsPrimarySystem g T lam P)
    (ht : ∀ l, (T l).BlockTriangular id) (hd : ∀ l i, T l i i = lam (g i) l)
    (c : α → κ → ℂ) (a₀ a : α) (h : H) :
    let N := primaryN P (primaryEval lam c a₀) (primarySlice T c a₀) a h
    N.StrictBlockTriangular id ∧ N * P h = N := by
  obtain ⟨_,hu,hp,_,hi,_⟩ := hs
  refine ⟨primaryN_strict (primarySlice_triangular T c a₀ ht)
    (primaryEval_diag T lam c a₀ g hd) hu hp a h,?_⟩
  dsimp only [primaryN]
  rw [smul_mul_assoc,Matrix.mul_assoc,(hi h).eq]

omit [DecidableEq H] in
/-- In the original real coordinates, both normalizing matrices descend
to the real unital algebra generated by T. No real triangular basis is used. -/
theorem primaryD_real_adjoin (hT : ∀ l i j, (T l i j).im = 0)
    (hP : ∀ h, P h ∈ Algebra.adjoin ℂ (Set.range T)) (σ : Equiv.Perm H)
    (hp : ∀ h, (P h).map (starRingEnd ℂ) = P (σ h))
    (hlam : ∀ h l, conj (lam h l) = lam (σ h) l)
    (c : α → κ → ℂ) (hc : ∀ a l, conj (c a l) = c a l) (a₀ : α) :
    let m := primaryEval lam c a₀
    primaryD P m ∈ Algebra.adjoin ℝ (Set.range T) ∧
      primaryInvD P m ∈ Algebra.adjoin ℝ (Set.range T) := by
  have hm := primaryEval_conj lam c a₀ σ hlam hc
  exact ⟨real_mem_adjoin hT (primaryD_mem hP _) (primaryD_real σ hp hm),
    real_mem_adjoin hT (primaryInvD_mem hP _) (primaryInvD_real σ hp hm)⟩

end PrimarySystem

end SimApprox
end
end

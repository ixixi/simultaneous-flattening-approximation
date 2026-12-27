module

public import SimApprox.Products.Normalized
public import SimApprox.Core.Signs

/-! # Inverting one joint contraction

A real functional separates all normalized character tensors. On
each primary component, the contracted matrix differs from its
character value by a nilpotent operator. A finite geometric sum
therefore gives an inverse in the original coordinates. -/

@[expose] public section
noncomputable section
namespace SimApprox.Products
open Matrix

variable {r d : ℕ} {ι α H : Type} [Fintype H] [Fintype α] {F : Sites ι α H r}

namespace Sites

/-- The scalar product of the local normalized characters. -/
def characterBlock (F : Sites ι α H r) (e : Fin d → ι) (h : H) (a : Fin d → α) : ℂ :=
  ∏ i, F.w h (e i) (a i)

/-- Apply a real functional to the block, extending it complex-linearly. -/
def jointMatrix (F : Sites ι α H r) (e : Fin d → ι) (f : (Fin d → α) → ℝ) : Mat r :=
  ∑ a, (f a : ℂ) • F.block e a

/-- The same functional acting on a character tensor. -/
def jointValue (F : Sites ι α H r) (e : Fin d → ι) (f : (Fin d → α) → ℝ) (h : H) : ℂ :=
  ∑ a, (f a : ℂ) * F.characterBlock e h a

theorem Valid.character_unit (hf : F.Valid) (e : Fin d → ι) (h : H) :
    ∑ a, ‖F.characterBlock e h a‖ ^ 2 = 1 := by
  have hw (i : ι) : ∑ a, ‖F.w h i a‖ ^ 2 = 1 := by
    rw [← vecNorm_sq, hf.unit, one_pow]
  simp only [characterBlock, norm_prod, ← Finset.prod_pow]
  exact (Fintype.prod_sum (fun i a => ‖F.w h (e i) a‖ ^ 2)).symm.trans (by simp [hw])

theorem Valid.exists_joint [Nonempty H] (hf : F.Valid) (e : Fin d → ι) :
    ∃ f : (Fin d → α) → ℝ, (∑ a, f a ^ 2) = 1 ∧
      ∀ h, 1 / (Real.sqrt 2 * (Fintype.card H : ℝ)) ≤ ‖F.jointValue e f h‖ :=
  joint_functional (F.characterBlock e) (hf.character_unit e)

private theorem projected_tail (hf : F.Valid) (h : H) (L : List (Mat r))
    (hl : ∀ M ∈ L, ∃ i a, M = F.N h i a) : F.P h * (L.prod * F.P h) = L.prod * F.P h := by
  cases L with
  | nil => simpa using hf.idem h
  | cons X L =>
    obtain ⟨i,a,rfl⟩ := hl X (List.mem_cons_self ..)
    have hN : F.P h * F.N h i a = F.N h i a := by
      have he := hf.decomp h i a
      rw [eq_sub_iff_add_eq'.mpr he.symm]
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, (hf.comm h i a).eq,
        Matrix.mul_assoc, hf.idem, Matrix.mul_smul, hf.idem]
    rw [List.prod_cons, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hN]

private theorem act_on_tail (hf : F.Valid) (h : H) (i : ι) (a : α) (L : List (Mat r))
    (hl : ∀ M ∈ L, ∃ j b, M = F.N h j b) :
    F.B i a * (L.prod * F.P h) =
      F.w h i a • (L.prod * F.P h) + (F.N h i a :: L).prod * F.P h := by
  have he := projected_tail hf h L hl
  calc
    _ = (F.B i a * F.P h) * (L.prod * F.P h) := by rw [Matrix.mul_assoc, he]
    _ = _ := by rw [hf.decomp, Matrix.add_mul, Matrix.smul_mul, he, List.prod_cons,
      Matrix.mul_assoc (F.N h i a)]

private theorem block_on_tail (hf : F.Valid) (h : H) (A : Mat r) (k : ℕ)
    (hk : ∀ L : List (Mat r), (∀ M ∈ L, ∃ i a, M = F.N h i a) →
      k < L.length → A * (L.prod * F.P h) = 0)
    (s : List (ι × α)) (L : List (Mat r))
    (hl : ∀ M ∈ L, ∃ i a, M = F.N h i a) (hlen : k ≤ L.length) :
    A * (s.map (fun p => F.B p.1 p.2)).prod * (L.prod * F.P h) =
      (s.map (fun p => F.w h p.1 p.2)).prod • (A * (L.prod * F.P h)) := by
  induction s using List.reverseRecOn generalizing L with
  | nil => simp
  | append_singleton s p ih =>
    have hl' : ∀ M ∈ F.N h p.1 p.2 :: L, ∃ i a, M = F.N h i a := by
      intro M hM
      rcases List.mem_cons.mp hM with hM | hM
      · exact ⟨_,_,hM⟩
      exact hl M hM
    have hlen' : k < (F.N h p.1 p.2 :: L).length := by simpa using hlen
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
    rw [← Matrix.mul_assoc A _ (F.B p.1 p.2), Matrix.mul_assoc (A * _) (F.B _ _),
      act_on_tail hf h _ _ L hl, Matrix.mul_add, Matrix.mul_smul,
      ih L hl hlen, ih _ hl' hlen'.le, hk _ hl' hlen', smul_zero, add_zero, smul_smul, mul_comm]

private theorem joint_on_tail (hf : F.Valid) (e : Fin d → ι) (f : (Fin d → α) → ℝ)
    (h : H) (A : Mat r) (k : ℕ)
    (hk : ∀ L : List (Mat r), (∀ M ∈ L, ∃ i a, M = F.N h i a) →
      k < L.length → A * (L.prod * F.P h) = 0)
    (L : List (Mat r)) (hl : ∀ M ∈ L, ∃ i a, M = F.N h i a) (hlen : k ≤ L.length) :
    A * F.jointMatrix e f * (L.prod * F.P h) =
      F.jointValue e f h • (A * (L.prod * F.P h)) := by
  rw [jointMatrix, jointValue, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_smul]
  have ht := block_on_tail hf h A k hk (List.ofFn (fun i => (e i, a i))) L hl hlen
  rw [List.map_ofFn, List.map_ofFn, List.prod_ofFn] at ht
  exact congrArg (fun M => (f a : ℂ) • M) ht

/-- The remainder of the geometric series vanishes after projection. -/
theorem Valid.joint_nil (hf : F.Valid) (e : Fin d → ι) (f : (Fin d → α) → ℝ)
    (h : H) (hz : F.jointValue e f h ≠ 0) :
    (1 - (F.jointValue e f h)⁻¹ • F.jointMatrix e f) ^ r * F.P h = 0 := by
  let Q := 1 - (F.jointValue e f h)⁻¹ • F.jointMatrix e f
  have aux (m : ℕ) : ∀ L : List (Mat r), (∀ M ∈ L, ∃ i a, M = F.N h i a) →
      r ≤ m + L.length → Q ^ m * (L.prod * F.P h) = 0 := by
    induction m with
    | zero =>
      intro L hl hlen
      have hn := hf.nil h (L.take r) (fun M hM => hl M (List.mem_of_mem_take hM))
        (by rw [List.length_take, min_eq_left (by omega)])
      rw [pow_zero, Matrix.one_mul, ← List.take_append_drop r L,
        List.prod_append, hn, Matrix.zero_mul, Matrix.zero_mul]
    | succ m ih =>
      intro L hl hlen
      by_cases hm : r ≤ m
      · rw [pow_succ', Matrix.mul_assoc, ih L hl (by omega), Matrix.mul_zero]
      have hk (W : List (Mat r)) (hw : ∀ M ∈ W, ∃ i a, M = F.N h i a)
          (hW : r - (m + 1) < W.length) : Q ^ m * (W.prod * F.P h) = 0 :=
        ih W hw (by omega)
      have ht := joint_on_tail hf e f h (Q ^ m) _ hk L hl (by omega)
      rw [pow_succ]
      change Q ^ m * (1 - (F.jointValue e f h)⁻¹ • F.jointMatrix e f) *
        (L.prod * F.P h) = 0
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
        ht, smul_smul, inv_mul_cancel₀ hz, one_smul, sub_self]
  simpa [Q] using aux r [] (by simp) (by simp)

/-- An explicit finite geometric inverse, summed over all components. -/
def jointInverse (F : Sites ι α H r) (e : Fin d → ι) (f : (Fin d → α) → ℝ) : Mat r :=
  ∑ h, (F.jointValue e f h)⁻¹ •
    ((∑ m ∈ Finset.range r, (1 - (F.jointValue e f h)⁻¹ • F.jointMatrix e f) ^ m) * F.P h)

theorem Valid.joint_mul_inverse (hf : F.Valid) (e : Fin d → ι) (f : (Fin d → α) → ℝ)
    (hz : ∀ h, F.jointValue e f h ≠ 0) : F.jointMatrix e f * F.jointInverse e f = 1 := by
  rw [jointInverse, Matrix.mul_sum]
  apply Eq.trans _ hf.sum
  refine Finset.sum_congr rfl fun h _ => ?_
  let Q := 1 - (F.jointValue e f h)⁻¹ • F.jointMatrix e f
  have he : (F.jointValue e f h)⁻¹ • F.jointMatrix e f = 1 - Q := (sub_sub_cancel _ _).symm
  have ht : (1 - Q) * (∑ i ∈ Finset.range r, Q ^ i) = 1 - Q ^ r := by
    rw [← neg_sub Q 1, neg_mul, mul_geom_sum, neg_sub]
  rw [Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_assoc]
  change ((F.jointValue e f h)⁻¹ • F.jointMatrix e f) *
    (∑ i ∈ Finset.range r, Q ^ i) * F.P h = F.P h
  rw [he, ht, Matrix.sub_mul, Matrix.one_mul, show Q ^ r * F.P h = 0 from
    hf.joint_nil e f h (hz h), sub_zero]

end Sites
end SimApprox.Products
end
end

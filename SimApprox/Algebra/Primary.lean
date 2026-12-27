module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Primary components in triangular coordinates

A single real polynomial depending only on the matrix size turns triangular
matrices with indicator diagonals into complementary idempotents. Products
of r strictly upper triangular r by r matrices vanish without any assumption
that the factors are equal.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Polynomial

variable {r : ℕ} {H κ : Type} [Fintype H] [DecidableEq H]

/-- Bézout interpolation at zero and one to order r. -/
theorem primary_polynomial (r : ℕ) :
    ∃ p : ℝ[X], X ^ r ∣ p ∧ (X - 1) ^ r ∣ 1 - p := by
  have h : IsCoprime (X : ℝ[X]) (X - 1) := by
    exact ⟨1,-1,by rw [one_mul, neg_one_mul, ← sub_eq_add_neg, sub_sub_cancel]⟩
  obtain ⟨a,b,hab⟩ := h.pow (m := r) (n := r)
  refine ⟨a * X ^ r, ⟨a,mul_comm _ _⟩, ⟨b,?_⟩⟩
  rw [sub_eq_iff_eq_add, mul_comm _ b, add_comm]
  exact hab.symm

/-- Each strictly upper triangular factor increases the first possible
nonzero column by at least one. -/
theorem strict_list_prod_zero (L : List (Matrix (Fin r) (Fin r) ℂ))
    (h : ∀ A ∈ L, A.StrictBlockTriangular id) (hl : r ≤ L.length) : L.prod = 0 := by
  have band (l : List (Matrix (Fin r) (Fin r) ℂ)) (ht : ∀ A ∈ l, A.StrictBlockTriangular id)
      (i j : Fin r) (hij : j.val < i.val + l.length) : l.prod i j = 0 := by
    induction l generalizing i with
    | nil =>
      rw [List.prod_nil, Matrix.one_apply, ite_eq_right]
      intro he
      simp [he] at hij
    | cons A l ih =>
      rw [List.prod_cons, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      rcases le_or_gt k i with hk|hk
      · rw [ht A (List.mem_cons_self ..) hk,zero_mul]
      rw [ih (fun B hB => ht B (.tail _ hB)) k (by simp only [List.length_cons] at hij; omega),
        mul_zero]
  ext i j
  exact band L h i j (by omega)

private theorem strict_of_diag {A : Matrix (Fin r) (Fin r) ℂ}
    (ht : A.BlockTriangular id) (hd : ∀ i, A i i = 0) : A.StrictBlockTriangular id := by
  intro i j h
  rcases (show j ≤ i from h).eq_or_lt with he|he
  · subst i
    exact hd _
  exact ht he

private theorem strict_pow_zero {A : Matrix (Fin r) (Fin r) ℂ}
    (ht : A.BlockTriangular id) (hd : ∀ i, A i i = 0) : A ^ r = 0 := by
  rw [← List.prod_replicate]
  apply strict_list_prod_zero _ _ (by simp)
  intro B hb
  rw [(List.mem_replicate.mp hb).2]
  exact strict_of_diag ht hd

private theorem diag_mul {A B : Matrix (Fin r) (Fin r) ℂ}
    (ha : A.BlockTriangular id) (hb : B.BlockTriangular id) (i : Fin r) :
    (A * B) i i = A i i * B i i :=
  congrFun (Matrix.BlockTriangular.diag_mul Function.injective_id ha hb) i

/-- Triangular polynomial functional calculus preserves each diagonal character. -/
theorem triangular_aeval {A : Matrix (Fin r) (Fin r) ℂ}
    (h : A.BlockTriangular id) (p : ℝ[X]) :
    (aeval A p).BlockTriangular id ∧ ∀ i, aeval A p i i = aeval (A i i) p := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    refine ⟨Matrix.blockTriangular_algebraMap a,fun i => ?_⟩
    rw [aeval_C,Algebra.algebraMap_eq_smul_one,Matrix.smul_apply,Matrix.one_apply_eq,
      Algebra.algebraMap_eq_smul_one]
  | add p q hp hq =>
    rw [map_add]
    refine ⟨hp.1.add hq.1,fun i => ?_⟩
    rw [Matrix.add_apply, hp.2, hq.2, map_add]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    refine ⟨ih.1.mul h,fun i => ?_⟩
    rw [diag_mul ih.1 h, ih.2, map_mul _ _ X, aeval_X]

/-- A matrix commuting with a generator commutes with every real polynomial in it. -/
theorem commute_aeval_left {A B : Matrix (Fin r) (Fin r) ℂ}
    (h : Commute A B) (p : ℝ[X]) : Commute (aeval A p) B := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact Algebra.commute_algebraMap_left a B
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_left hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact ih.mul_left h

private theorem primary_idempotent {A : Matrix (Fin r) (Fin r) ℂ}
    (ht : A.BlockTriangular id) (hd : ∀ i, A i i = 0 ∨ A i i = 1)
    {p : ℝ[X]} (hp : X ^ r ∣ p) (hq : (X - 1) ^ r ∣ 1 - p) :
    IsIdempotentElem (aeval A p) := by
  have hn : (A * (A - 1)) ^ r = 0 := by
    have hu := ht.sub Matrix.blockTriangular_one
    apply strict_pow_zero (ht.mul hu)
    intro i
    rw [diag_mul ht hu, Matrix.sub_apply, Matrix.one_apply_eq]
    rcases hd i with he|he <;> simp [he]
  have hdiv : (X * (X - 1)) ^ r ∣ p * (1 - p) := by
    rw [mul_pow]
    exact mul_dvd_mul hp hq
  obtain ⟨b,hb⟩ := hdiv
  have hzero : aeval A (p * (1 - p)) = 0 := by
    rw [hb,map_mul,map_pow,map_mul,map_sub,map_one,aeval_X,hn,zero_mul]
  rw [map_mul,map_sub,map_one,Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hzero
  exact hzero.symm

private theorem product_projected (P : Matrix (Fin r) (Fin r) ℂ)
    (hp : P * P = P) (L : List (Matrix (Fin r) (Fin r) ℂ))
    (hc : ∀ A ∈ L, Commute A P) :
    L.prod * P = (L.map (· * P)).prod * P := by
  induction L with
  | nil => rfl
  | cons A L ih =>
    have h : ∀ B ∈ L, Commute B P := fun B hB => hc B (.tail _ hB)
    have he : P * (L.prod * P) = L.prod * P := by
      rw [← Matrix.mul_assoc, (Commute.list_prod_left L P h).symm.eq, Matrix.mul_assoc, hp]
    rw [List.prod_cons, List.map_cons, List.prod_cons, Matrix.mul_assoc,
      Matrix.mul_assoc (A * P), ← ih h, Matrix.mul_assoc A P, he]

/-- Products of r centered generators vanish on a common component.
This argument allows repeated generators in any order. -/
theorem primary_mixed_zero (T : κ → Matrix (Fin r) (Fin r) ℂ)
    (lam : κ → ℂ) (P : Matrix (Fin r) (Fin r) ℂ)
    (ht : ∀ a, (T a).BlockTriangular id) (hu : P.BlockTriangular id)
    (hp : IsIdempotentElem P) (hc : ∀ a, Commute P (T a))
    (hd : ∀ i, P i i = 0 ∨ ∀ a, T a i i = lam a)
    (l : Fin r → κ) :
    (List.ofFn fun i => T (l i) - lam (l i) • 1).prod * P = 0 := by
  let A (a : κ) := T a - lam a • (1 : Matrix (Fin r) (Fin r) ℂ)
  let L := List.ofFn fun i => A (l i)
  have hL : ∀ B ∈ L, Commute B P := by
    intro B hB
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hB
    unfold A
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (hc _).symm.sub_left (Algebra.commute_algebraMap_left _ _)
  have hz (a : κ) : (A a * P).StrictBlockTriangular id := by
    have ha : (A a).BlockTriangular id :=
      (ht a).sub (Matrix.blockTriangular_one.smul _)
    apply strict_of_diag (ha.mul hu)
    intro i
    rw [diag_mul ha hu]
    rcases hd i with hi|hi
    · rw [hi, mul_zero]
    simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, hi, sub_self, zero_mul]
  have hnil : (L.map (· * P)).prod = 0 := by
    apply strict_list_prod_zero _ _ (by simp [L])
    intro B hB
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hB
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hC
    exact hz _
  change L.prod * P = 0
  rw [product_projected P hp L hL, hnil, zero_mul]

/-- The algebraic identities of Lemma 5.1. The groups are the fibers of
g, and every group occurs. No bounds or separation estimates enter here. -/
theorem primary_components (hr : 0 < r) {p : ℝ[X]} (hp : X ^ r ∣ p)
    (hq : (X - 1) ^ r ∣ 1 - p) (g : Fin r → H) (hg : Function.Surjective g)
    (Q : H → Matrix (Fin r) (Fin r) ℂ) (T : κ → Matrix (Fin r) (Fin r) ℂ)
    (lam : H → κ → ℂ)
    (hQ : ∀ h, (Q h).BlockTriangular id) (hT : ∀ a, (T a).BlockTriangular id)
    (hD : ∀ h i, Q h i i = if g i = h then 1 else 0)
    (hL : ∀ a i, T a i i = lam (g i) a)
    (hQQ : ∀ h j, Commute (Q h) (Q j)) (hQT : ∀ h a, Commute (Q h) (T a)) :
    let P := fun h => aeval (Q h) p
    (∀ h, (P h).BlockTriangular id) ∧
    (∀ h i, P h i i = if g i = h then 1 else 0) ∧
    (∀ h, P h ≠ 0) ∧ (∀ h, IsIdempotentElem (P h)) ∧
    (∀ h j, P h * P j = if h = j then P h else 0) ∧
    (∑ h, P h) = 1 ∧ (∀ h a, Commute (P h) (T a)) ∧
    ∀ h (l : Fin r → κ), (List.ofFn fun i => T (l i) - lam h (l i) • 1).prod * P h = 0 := by
  let P := fun h => aeval (Q h) p
  have hzero : aeval (0 : ℂ) p = 0 := by
    obtain ⟨u,hu⟩ := hp
    rw [hu,map_mul,map_pow,aeval_X,zero_pow hr.ne',zero_mul]
  have hone : aeval (1 : ℂ) p = 1 := by
    obtain ⟨v,hv⟩ := hq
    have he := congrArg (aeval (1 : ℂ)) hv
    rw [map_sub,map_one,map_mul,map_pow,map_sub,map_one,aeval_X,sub_self,
      zero_pow hr.ne',zero_mul,sub_eq_zero] at he
    exact he.symm
  have hu (h) : (P h).BlockTriangular id := (triangular_aeval (hQ h) p).1
  have hd (h i) : P h i i = if g i = h then 1 else 0 := by
    unfold P
    rw [(triangular_aeval (hQ h) p).2, hD]
    split
    · exact hone
    exact hzero
  have hne (h) : P h ≠ 0 := by
    obtain ⟨i,rfl⟩ := hg h
    intro he
    have hdi := hd (g i) i
    simp [he] at hdi
  have hi (h) : IsIdempotentElem (P h) := by
    refine primary_idempotent (hQ h) (fun i => ?_) hp hq
    rw [hD]
    split <;> simp
  have hmul (h j) : P h * P j = if h = j then P h else 0 := by
    split
    · next he =>
      subst j
      exact hi h
    · next he =>
      have hc : Commute (P h) (P j) :=
        (commute_aeval_left (commute_aeval_left (hQQ h j) p).symm p).symm
      have hij := IsIdempotentElem.mul_of_commute hc (hi h) (hi j)
      rw [← hij.pow_eq hr.ne']
      apply strict_pow_zero ((hu h).mul (hu j))
      intro i
      rw [diag_mul (hu h) (hu j), hd, hd]
      by_cases hai : g i = h
      · simp [hai,he]
      simp [hai]
  have hsum : ∑ h, P h = 1 := by
    have his : IsIdempotentElem (∑ h, P h) := by
      change (∑ h, P h) * (∑ h, P h) = ∑ h, P h
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.mul_sum]
      simp [hmul]
    have htri : (∑ h, P h).BlockTriangular id := by
      intro i j hij
      rw [Matrix.sum_apply]
      exact Finset.sum_eq_zero (fun h _ => hu h hij)
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [← his.one_sub.pow_eq hr.ne']
    apply strict_pow_zero (Matrix.blockTriangular_one.sub htri)
    intro i
    simp [Matrix.sum_apply,hd]
  have hc (h a) : Commute (P h) (T a) := commute_aeval_left (hQT h a) p
  refine ⟨hu,hd,hne,hi,hmul,hsum,hc,?_⟩
  intro h l
  refine primary_mixed_zero T (lam h) (P h) hT (hu h) (hi h) (hc h) ?_ l
  intro i
  by_cases he : g i = h
  · exact Or.inr (fun a => (hL a i).trans (by rw [he]))
  exact Or.inl ((hd h i).trans (ite_eq_right he))

end SimApprox
end
end

module

public import SimApprox.Core.ExactRank
public import SimApprox.Algebra.Transport
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # Characters of the corrected algebra

Mixed vanishing on a primary component lowers the joint generalized
eigenvector order under multiplication by any centered polynomial.
It follows that evaluation at the corresponding diagonal vector
descends to the generated algebra without a change of basis.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix MvPolynomial
open scoped IsMulCommutative

variable {κ H : Type} {r : ℕ} {T : κ → Matrix (Fin r) (Fin r) ℂ}
    {lam : H → κ → ℂ} {P : H → Matrix (Fin r) (Fin r) ℂ}

/-- Simultaneous polynomial evaluation in the commutative generated
algebra, viewed in the original basis by the inclusion map. -/
def jointEval (T : κ → Matrix (Fin r) (Fin r) ℂ) (hT : ∀ i j, Commute (T i) (T j)) :
    MvPolynomial κ ℂ →ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ :=
  let _ := comm_adjoin T hT
  (Algebra.adjoin ℂ (Set.range T)).val.comp
    (MvPolynomial.aeval (fun i => (⟨T i,Algebra.subset_adjoin (Set.mem_range_self i)⟩ :
      Algebra.adjoin ℂ (Set.range T))))

variable (hT : ∀ i j, Commute (T i) (T j))

theorem jointEval_X (i : κ) : jointEval T hT (X i) = T i := by
  let _ := comm_adjoin T hT
  rw [jointEval,AlgHom.comp_apply,aeval_X]
  rfl

theorem jointEval_C (c : ℂ) : jointEval T hT (C c) = c • 1 := by
  rw [show C c = algebraMap ℂ (MvPolynomial κ ℂ) c from rfl,AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one]

theorem jointEval_mem (q : MvPolynomial κ ℂ) :
    jointEval T hT q ∈ Algebra.adjoin ℂ (Set.range T) := by
  let _ := comm_adjoin T hT
  unfold jointEval
  exact Subtype.property _

theorem jointEval_surjective (A : Algebra.adjoin ℂ (Set.range T)) :
    ∃ q, jointEval T hT q = A.val := by
  have le : Algebra.adjoin ℂ (Set.range T) ≤ (jointEval T hT).range := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact ⟨X i,jointEval_X hT i⟩
  exact le A.property

private theorem eigen_polynomial {w : κ → ℂ} {Z : Matrix (Fin r) (Fin r) ℂ}
    (hz : ∀ i, T i * Z = w i • Z) (q : MvPolynomial κ ℂ) :
    jointEval T hT q * Z = eval w q • Z := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [jointEval_C,eval_C,smul_mul_assoc,Matrix.one_mul]
  | add p q hp hq => rw [_root_.map_add,_root_.map_add,Matrix.add_mul,hp,hq,add_smul]
  | mul_X p i hp =>
    rw [_root_.map_mul,_root_.map_mul,jointEval_X,eval_X,Matrix.mul_assoc,hz,
      Matrix.mul_smul,hp,smul_smul,mul_comm (w i)]


/-- If mixed products of n+1 centered generators kill Z, mixed products
of n centered generators kill the image of Z by a centered polynomial. -/
theorem jointEval_lower {w : κ → ℂ} {n : ℕ} {Z : Matrix (Fin r) (Fin r) ℂ}
    (hz : ∀ l : Fin (n+1) → κ, (List.ofFn fun i => T (l i) - w (l i) • 1).prod * Z = 0)
    (q : MvPolynomial κ ℂ) (l : Fin n → κ) :
    (List.ofFn fun i => T (l i) - w (l i) • 1).prod *
      ((jointEval T hT q - eval w q • 1) * Z) = 0 := by
  let _ := comm_adjoin T hT
  let A := Algebra.adjoin ℂ (Set.range T)
  let Y := (List.ofFn fun i => T (l i) - w (l i) • 1).prod
  have hy : Y ∈ A := by
    apply A.list_prod_mem
    intro X hX
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hX
    exact A.sub_mem (Algebra.subset_adjoin (Set.mem_range_self _)) (A.smul_mem A.one_mem _)
  have he (i : κ) : T i * (Y * Z) = w i • (Y * Z) := by
    have h := hz (Fin.cons i l)
    simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.prod_cons,
      Matrix.mul_assoc,Matrix.sub_mul,smul_mul_assoc,Matrix.one_mul] at h
    exact sub_eq_zero.mp h
  have hq : jointEval T hT q - eval w q • 1 ∈ A :=
    A.sub_mem (jointEval_mem hT q) (A.smul_mem A.one_mem _)
  change Y * _ = _
  rw [← Matrix.mul_assoc,setLike_mul_comm hy hq,Matrix.mul_assoc,
    Matrix.sub_mul,smul_mul_assoc,Matrix.one_mul,eigen_polynomial hT he,sub_self]

private def centerKills (T : κ → Matrix (Fin r) (Fin r) ℂ) (w : κ → ℂ) (n : ℕ)
    (Z : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ∀ l : Fin n → κ, (List.ofFn fun i => T (l i) - w (l i) • 1).prod * Z = 0

/-- Mixed vanishing passes from generators to arbitrary polynomials. -/
theorem jointEval_mixed {w : κ → ℂ} {Z : Matrix (Fin r) (Fin r) ℂ}
    (L : List (MvPolynomial κ ℂ))
    (hz : ∀ l : Fin L.length → κ, (List.ofFn fun i => T (l i) - w (l i) • 1).prod * Z = 0) :
    (L.map fun q => jointEval T hT q - eval w q • 1).prod * Z = 0 := by
  induction L using List.reverseRecOn generalizing Z with
  | nil => simpa using hz Fin.elim0
  | append_singleton L q ih =>
    rw [List.map_append,List.map_singleton,List.prod_append,List.prod_singleton,Matrix.mul_assoc]
    change centerKills T w (L ++ [q]).length Z at hz
    simp only [List.length_append,List.length_singleton] at hz
    exact ih (jointEval_lower hT hz q)

variable [Fintype H] [DecidableEq H]

/-- On the image of a corrected projection, q(T) differs from its
character value by a nilpotent of exponent at most r. -/
theorem PrimaryDecomposition.polynomial_nilpotent (h : PrimaryDecomposition T lam P)
    (g : H) (q : MvPolynomial κ ℂ) :
    (jointEval T hT q - eval (lam g) q • 1) ^ r * P g = 0 := by
  have hq := jointEval_mixed hT (w := lam g) (Z := P g) (List.replicate r q)
    (by
      change centerKills T _ (List.replicate r q).length _
      rw [List.length_replicate]
      exact h.2.2.2.2.2.2 g)
  simpa using hq


/-- A polynomial relation at the corrected matrices vanishes at every
corrected joint diagonal vector. Nonzero projections are essential. -/
theorem PrimaryDecomposition.eval_eq_zero (h : PrimaryDecomposition T lam P)
    (g : H) {q : MvPolynomial κ ℂ} (hq : jointEval T hT q = 0) :
    eval (lam g) q = 0 := by
  have he := h.polynomial_nilpotent hT g q
  rw [hq,zero_sub,← neg_smul,smul_pow,one_pow,smul_mul_assoc,Matrix.one_mul] at he
  by_contra hn
  exact (smul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hn)) (h.2.1 g)) he

theorem PrimaryDecomposition.eval_eq (h : PrimaryDecomposition T lam P)
    (g : H) {p q : MvPolynomial κ ℂ} (hpq : jointEval T hT p = jointEval T hT q) :
    eval (lam g) p = eval (lam g) q := by
  have he : jointEval T hT (p - q) = 0 := by rw [map_sub,hpq,sub_self]
  exact sub_eq_zero.mp ((map_sub (eval (lam g)) p q).symm.trans (h.eval_eq_zero hT g he))


omit [Fintype H] [DecidableEq H] in
def jointCharacterValue (hT : ∀ i j, Commute (T i) (T j)) (w : κ → ℂ)
    (A : Algebra.adjoin ℂ (Set.range T)) : ℂ :=
  eval w (jointEval_surjective hT A).choose

theorem jointCharacterValue_eq (h : PrimaryDecomposition T lam P)
    (g : H) (A : Algebra.adjoin ℂ (Set.range T)) {q : MvPolynomial κ ℂ}
    (hq : jointEval T hT q = A.val) :
    jointCharacterValue hT (lam g) A = eval (lam g) q :=
  h.eval_eq hT g ((jointEval_surjective hT A).choose_spec.trans hq.symm)

/-- The character on the generated algebra attached to g. This construction
does not require a triangular basis of the corrected matrices. -/
def PrimaryDecomposition.character (hT : ∀ i j, Commute (T i) (T j))
    (h : PrimaryDecomposition T lam P) (g : H) :
    Algebra.adjoin ℂ (Set.range T) →ₐ[ℂ] ℂ where
  toFun := jointCharacterValue hT (lam g)
  map_one' := (jointCharacterValue_eq hT h g 1 (q := 1) (map_one _)).trans (map_one _)
  map_zero' := (jointCharacterValue_eq hT h g 0 (q := 0) (map_zero _)).trans (map_zero _)
  map_add' A B := by
    obtain ⟨p,hp⟩ := jointEval_surjective hT A
    obtain ⟨q,hq⟩ := jointEval_surjective hT B
    have hs : jointEval T hT (p+q) = (A+B).val := by rw [_root_.map_add,hp,hq]; rfl
    rw [jointCharacterValue_eq hT h g _ hs,jointCharacterValue_eq hT h g _ hp,
      jointCharacterValue_eq hT h g _ hq,_root_.map_add]
  map_mul' A B := by
    obtain ⟨p,hp⟩ := jointEval_surjective hT A
    obtain ⟨q,hq⟩ := jointEval_surjective hT B
    have hs : jointEval T hT (p*q) = (A*B).val := by rw [_root_.map_mul,hp,hq]; rfl
    rw [jointCharacterValue_eq hT h g _ hs,jointCharacterValue_eq hT h g _ hp,
      jointCharacterValue_eq hT h g _ hq,_root_.map_mul]
  commutes' c := by
    have he : jointEval T hT (C c) = (algebraMap ℂ (Algebra.adjoin ℂ (Set.range T)) c).val := by
      rw [jointEval_C,Algebra.algebraMap_eq_smul_one]
      rfl
    exact (jointCharacterValue_eq hT h g _ he).trans (eval_C _)

theorem PrimaryDecomposition.character_eval (h : PrimaryDecomposition T lam P)
    (g : H) (q : MvPolynomial κ ℂ) :
    h.character hT g ⟨jointEval T hT q,jointEval_mem hT q⟩ = eval (lam g) q :=
  jointCharacterValue_eq hT h g ⟨jointEval T hT q,jointEval_mem hT q⟩ (q := q) rfl

theorem PrimaryDecomposition.character_generator (h : PrimaryDecomposition T lam P)
    (g : H) (i : κ) :
    h.character hT g ⟨T i,Algebra.subset_adjoin (Set.mem_range_self i)⟩ = lam g i :=
  (jointCharacterValue_eq hT h g ⟨T i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
    (jointEval_X hT i)).trans (eval_X _)

theorem PrimaryDecomposition.character_nilpotent (h : PrimaryDecomposition T lam P)
    (g : H) (A : Algebra.adjoin ℂ (Set.range T)) :
    (A.val - h.character hT g A • 1) ^ r * P g = 0 := by
  obtain ⟨q,hq⟩ := jointEval_surjective hT A
  have he : h.character hT g A = eval (lam g) q := jointCharacterValue_eq hT h g A hq
  rw [he,← hq]
  exact h.polynomial_nilpotent hT g q

/-- The centered endomorphism extended by zero away from the primary
component is nilpotent in the original matrix ring. -/
theorem PrimaryDecomposition.character_projected (h : PrimaryDecomposition T lam P)
    (g : H) (A : Algebra.adjoin ℂ (Set.range T)) :
    IsNilpotent ((A.val - h.character hT g A • 1) * P g) := by
  let _ := comm_adjoin T hT
  have hr : r ≠ 0 := by
    intro he
    subst r
    exact h.2.1 g (Matrix.ext fun i => Fin.elim0 i)
  let S := Algebra.adjoin ℂ (Set.range T)
  have hm := S.sub_mem A.property (S.smul_mem S.one_mem (h.character hT g A))
  have hc : Commute (A.val - h.character hT g A • 1) (P g) := setLike_mul_comm hm (h.1 g)
  exact ⟨r,by rw [hc.mul_pow,(h.2.2.1 g).pow_eq hr,h.character_nilpotent hT g A]⟩

/-- Evaluation of a primary projection is the Kronecker delta. -/
theorem PrimaryDecomposition.character_projection (h : PrimaryDecomposition T lam P)
    (g b : H) : h.character hT g ⟨P b,h.1 b⟩ = if b = g then 1 else 0 := by
  let A : Algebra.adjoin ℂ (Set.range T) := ⟨P b,h.1 b⟩
  let c := h.character hT g A
  let t : ℂ := if b = g then 1 else 0
  let Z := P b - c • 1
  have he : Z * P g = (t-c) • P g := by
    unfold Z
    rw [Matrix.sub_mul,smul_mul_assoc,Matrix.one_mul,
      h.2.2.2.1,sub_smul]
    by_cases hbg : b = g <;> simp [t,hbg]
  have hp (n : ℕ) : Z^n * P g = (t-c)^n • P g := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',Matrix.mul_assoc,ih,Matrix.mul_smul,he,smul_smul,pow_succ]
  have hz : (t-c)^r • P g = 0 := (hp r).symm.trans (h.character_nilpotent hT g A)
  by_contra hn
  exact (smul_ne_zero (pow_ne_zero r (sub_ne_zero.mpr (Ne.symm hn))) (h.2.1 g)) hz

end SimApprox
end
end

module

public import SimApprox.Products.ArrayNorm
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Contraction and restoration of arrays of rectangular matrices -/

@[expose] public section
noncomputable section
namespace SimApprox.Products

variable {E I J K A : Type} [Fintype E] [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  {r : ℕ}

def frob (M : Matrix I J ℂ) : ℝ := √(matrixSqF M)

def rowNorm (X : A → Matrix E (Fin r) ℂ) : ℝ := √(∑ a, matrixSqF (X a))

theorem frob_nonneg (M : Matrix I J ℂ) : 0 ≤ frob M := Real.sqrt_nonneg _

theorem rowNorm_nonneg (X : A → Matrix E (Fin r) ℂ) : 0 ≤ rowNorm X := Real.sqrt_nonneg _

theorem frob_sq (M : Matrix I J ℂ) : frob M ^ 2 = matrixSqF M :=
  Real.sq_sqrt (matrixSqF_nonneg _)

theorem rowNorm_sq (X : A → Matrix E (Fin r) ℂ) : rowNorm X ^ 2 = ∑ a, matrixSqF (X a) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => matrixSqF_nonneg _)

theorem frob_mul (M : Matrix I J ℂ) (N : Matrix J K ℂ) : frob (M * N) ≤ frob M * frob N := by
  unfold frob
  rw [← Real.sqrt_mul (matrixSqF_nonneg _)]
  exact Real.sqrt_le_sqrt (matrixSqF_mul_le _ _)

theorem frob_smul (z : ℂ) (M : Matrix I J ℂ) : frob (z • M) = ‖z‖ * frob M := by
  apply (sq_eq_sq₀ (frob_nonneg _) (mul_nonneg (norm_nonneg _) (frob_nonneg _))).mp
  rw [frob_sq,mul_pow,frob_sq]
  simp only [matrixSqF,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]

theorem frob_neg (M : Matrix I J ℂ) : frob (-M) = frob M := by
  simp [frob,matrixSqF]

theorem frob_add (M N : Matrix I J ℂ) : frob (M + N) ≤ frob M + frob N := by
  let e (X : Matrix I J ℂ) : EuclideanSpace ℂ (I × J) :=
    WithLp.toLp 2 fun b => X b.1 b.2
  have he (X) : frob X = ‖e X‖ := by rw [EuclideanSpace.norm_eq,Fintype.sum_prod_type]; rfl
  rw [he,he,he]
  exact norm_add_le (e M) (e N)

theorem rowNorm_add (X Y : A → Matrix E (Fin r) ℂ) :
    rowNorm (X + Y) ≤ rowNorm X + rowNorm Y := by
  let e (Z : A → Matrix E (Fin r) ℂ) : EuclideanSpace ℂ (A × E × Fin r) :=
    WithLp.toLp 2 fun b => Z b.1 b.2.1 b.2.2
  have he (Z) : rowNorm Z = ‖e Z‖ := by
    simp only [rowNorm,matrixSqF,EuclideanSpace.norm_eq,Fintype.sum_prod_type]; rfl
  rw [he,he,he]
  exact norm_add_le (e X) (e Y)

theorem rowNorm_triangle (X Y Z : A → Matrix E (Fin r) ℂ) :
    rowNorm (X-Z) ≤ rowNorm (X-Y) + rowNorm (Y-Z) := by
  simpa only [sub_add_sub_cancel] using rowNorm_add (X-Y) (Y-Z)

theorem frob_sum {β : Type} (s : Finset β) (M : β → Matrix I J ℂ) :
    frob (∑ b ∈ s, M b) ≤ ∑ b ∈ s, frob (M b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frob,matrixSqF]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (frob_add _ _).trans (add_le_add le_rfl ih)

theorem frob_scalar_contraction (w : A → ℂ) (X : A → Matrix E (Fin r) ℂ) :
    frob (∑ a, w a • X a) ≤ vecNorm w * rowNorm X := by
  apply (frob_sum _ _).trans
  simp only [frob_smul]
  simpa only [vecNorm,rowNorm,frob_sq] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => ‖w a‖) (fun a => frob (X a))

/-- Contract right against a matrix-valued array. -/
def contractRows (X : A → Matrix E (Fin r) ℂ) (U : A → Mat r) : Matrix E (Fin r) ℂ :=
  ∑ a, X a * U a

theorem frob_contract (X : A → Matrix E (Fin r) ℂ) (U : A → Mat r) :
    frob (contractRows X U) ≤ rowNorm X * arrayNorm U := by
  apply (frob_sum _ _).trans
  refine (Finset.sum_le_sum (fun a _ => frob_mul (X a) (U a))).trans ?_
  simpa only [rowNorm,arrayNorm,frob_sq] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => frob (X a)) (fun a => frob (U a))

theorem rowNorm_restore (C : Matrix E (Fin r) ℂ) (U : A → Mat r) :
    rowNorm (fun a => C * U a) ≤ frob C * arrayNorm U := by
  unfold rowNorm frob arrayNorm
  rw [← Real.sqrt_mul (matrixSqF_nonneg _), Finset.mul_sum]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun _ _ => matrixSqF_mul_le _ _)

/-- A common unit weight field times one matrix. -/
theorem arrayNorm_smul (w : A → ℂ) (M : Mat r) :
    arrayNorm (fun a => w a • M) = vecNorm w * frob M := by
  apply (sq_eq_sq₀ (arrayNorm_nonneg _) (mul_nonneg (vecNorm_nonneg _) (frob_nonneg _))).mp
  rw [arrayNorm_sq,mul_pow,vecNorm_sq,frob_sq,Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [← frob_sq,frob_smul,mul_pow,frob_sq]

end SimApprox.Products
end
end

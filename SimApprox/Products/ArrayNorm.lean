module

public import SimApprox.Core.Readout
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Frobenius norm of a matrix-valued array

Adding a site multiplies the bound by the local Euclidean norm for a
scalar coefficient and by the local Frobenius norm for a matrix. In
particular a unit vector costs exactly one, irrespective of the length
of the array on the remaining sites.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products

abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

variable {r d : ℕ} {ι α : Type} [Fintype ι] [Fintype α]

def arrayNorm (X : ι → Mat r) : ℝ := √(∑ a, matrixSqF (X a))

def vecNorm (w : α → ℂ) : ℝ := √(∑ a, ‖w a‖ ^ 2)

theorem arrayNorm_nonneg (X : ι → Mat r) : 0 ≤ arrayNorm X := Real.sqrt_nonneg _

theorem vecNorm_nonneg (w : α → ℂ) : 0 ≤ vecNorm w := Real.sqrt_nonneg _

theorem arrayNorm_sq (X : ι → Mat r) : arrayNorm X ^ 2 = ∑ a, matrixSqF (X a) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => matrixSqF_nonneg _)

theorem vecNorm_sq (w : α → ℂ) : vecNorm w ^ 2 = ∑ a, ‖w a‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

@[simp] theorem arrayNorm_zero : arrayNorm (0 : ι → Mat r) = 0 := by
  simp [arrayNorm, matrixSqF]

@[simp] theorem arrayNorm_empty (P : Mat r) :
    arrayNorm (fun _ : Fin 0 → α => P) = √(matrixSqF P) := by
  simp [arrayNorm]

theorem arrayNorm_add_le (X Y : ι → Mat r) :
    arrayNorm (X + Y) ≤ arrayNorm X + arrayNorm Y := by
  let e (Z : ι → Mat r) : EuclideanSpace ℂ (ι × Fin r × Fin r) :=
    WithLp.toLp 2 fun b => Z b.1 b.2.1 b.2.2
  have he (Z : ι → Mat r) : arrayNorm Z = ‖e Z‖ := by
    simp only [arrayNorm, matrixSqF, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    rfl
  rw [he, he, he]
  exact norm_add_le (e X) (e Y)

theorem arrayNorm_sum_le {β : Type} (s : Finset β) (X : β → ι → Mat r) :
    arrayNorm (∑ b ∈ s, X b) ≤ ∑ b ∈ s, arrayNorm (X b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (arrayNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Tensor a scalar vector onto the left of a matrix-valued array. -/
def consScalar (w : α → ℂ) (X : (Fin d → α) → Mat r) (a : Fin (d+1) → α) : Mat r :=
  w (a 0) • X (fun i => a i.succ)

/-- Multiply on the left by an additional matrix-valued site. -/
def consMul (N : α → Mat r) (X : (Fin d → α) → Mat r) (a : Fin (d+1) → α) : Mat r :=
  N (a 0) * X (fun i => a i.succ)

private theorem head_sum (f : α → Mat r → Mat r) (X : (Fin d → α) → Mat r) :
    (∑ a : Fin (d+1) → α, matrixSqF (f (a 0) (X (fun i => a i.succ)))) =
      ∑ x : α, ∑ b : Fin d → α, matrixSqF (f x (X b)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => α)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro b _
  change matrixSqF (f (Fin.cons (α := fun _ : Fin (d+1) => α) x b 0) (X (fun i => Fin.cons (α := fun _ : Fin (d+1) => α) x b i.succ))) = _
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem arrayNorm_consScalar (w : α → ℂ) (X : (Fin d → α) → Mat r) :
    arrayNorm (consScalar w X) = vecNorm w * arrayNorm X := by
  apply (sq_eq_sq₀ (arrayNorm_nonneg _) (mul_nonneg (vecNorm_nonneg _) (arrayNorm_nonneg _))).mp
  rw [arrayNorm_sq, mul_pow, vecNorm_sq, arrayNorm_sq]
  unfold consScalar
  rw [head_sum (fun x M => w x • M) X, Finset.sum_mul]
  simp only [matrixSqF, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem arrayNorm_consMul (N : α → Mat r) (X : (Fin d → α) → Mat r) :
    arrayNorm (consMul N X) ≤ arrayNorm N * arrayNorm X := by
  apply (sq_le_sq₀ (arrayNorm_nonneg _) (mul_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _))).mp
  rw [arrayNorm_sq, mul_pow, arrayNorm_sq, arrayNorm_sq]
  unfold consMul
  rw [head_sum (fun x M => N x * M) X, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => matrixSqF_mul_le _ _

theorem arrayNorm_consScalar_sub (w v : α → ℂ) (X Y : (Fin d → α) → Mat r) :
    arrayNorm (consScalar w X - consScalar v Y) ≤
      vecNorm w * arrayNorm (X-Y) + vecNorm (w-v) * arrayNorm Y := by
  have he : consScalar w X - consScalar v Y = consScalar w (X-Y) + consScalar (w-v) Y := by
    funext a
    simp only [Pi.sub_apply, consScalar, Pi.add_apply, smul_sub, sub_smul, sub_add_sub_cancel]
  rw [he, ← arrayNorm_consScalar, ← arrayNorm_consScalar]
  exact arrayNorm_add_le _ _

theorem arrayNorm_consMul_sub (N M : α → Mat r) (X Y : (Fin d → α) → Mat r) :
    arrayNorm (consMul N X - consMul M Y) ≤
      arrayNorm N * arrayNorm (X-Y) + arrayNorm (N-M) * arrayNorm Y := by
  have he : consMul N X - consMul M Y = consMul N (X-Y) + consMul (N-M) Y := by
    funext a
    simp only [Pi.sub_apply, consMul, Pi.add_apply, Matrix.mul_sub, Matrix.sub_mul,
      sub_add_sub_cancel]
  rw [he]
  exact (arrayNorm_add_le _ _).trans (add_le_add (arrayNorm_consMul _ _) (arrayNorm_consMul _ _))

end SimApprox.Products
end
end

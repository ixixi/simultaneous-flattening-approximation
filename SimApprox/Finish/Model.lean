module

public import SimApprox.Core.RepairCuts
public import SimApprox.Extract.Gap

/-! # The three factors of the reconstruction

Keep the regular site product as a single array. Its norm already
includes the sum over every regular coordinate. No factor depending
on the size of that coordinate space enters the estimate.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Products Finset Filter

variable {r d : ℕ} {m : Fin d → ℕ} {E P : Finset (Fin d)}
  (C : Matrix (Coord m E) (Fin r) ℂ) (L : Matrix (Coord m P) (Fin r) ℂ)
  (A : Coord m (P ∪ E)ᶜ → Mat r)

/-- The row coefficient, the regular matrix product, and the reference frame. -/
def tensorModel : Arr ℂ m :=
  fun x => dotProduct (C (split_equiv m E x).1)
    ((A (split_equiv m (P ∪ E)ᶜ x).1).mulVec (L (split_equiv m P x).1))

theorem sqF_tensorModel (h : Disjoint P E) :
    sqF (tensorModel C L A) = ∑ a, matrixSqF (C * (A a * Lᵀ)) := by
  let e := (split_equiv m (P ∪ E)).trans
    (Equiv.prodCongr (splitUnion m h) (Equiv.refl _))
  let f : ((Coord m P × Coord m E) × Coord m (P ∪ E)ᶜ) → ℝ :=
    fun x => ‖(C * (A x.2 * Lᵀ)) x.1.2 x.1.1‖^2
  have he : sqF (tensorModel C L A) = ∑ x, f (e x) := rfl
  rw [he,e.sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  rfl

theorem sqF_tensorModel_le (h : Disjoint P E) :
    sqF (tensorModel C L A) ≤ frob C ^ 2 * (arrayNorm A ^ 2 * frob L ^ 2) := by
  rw [sqF_tensorModel _ _ _ h,frob_sq,arrayNorm_sq,frob_sq,sum_mul,mul_sum]
  refine sum_le_sum fun a _ => (matrixSqF_mul_le _ _).trans ?_
  exact mul_le_mul_of_nonneg_left ((matrixSqF_mul_le _ _).trans_eq
    (by rw [matrixSqF_transpose])) (matrixSqF_nonneg _)

theorem tensorModel_sub_C (C' : Matrix (Coord m E) (Fin r) ℂ) :
    tensorModel C L A - tensorModel C' L A = tensorModel (C-C') L A := by
  funext x
  exact (sub_dotProduct _ _ _).symm

theorem tensorModel_sub_L (L' : Matrix (Coord m P) (Fin r) ℂ) :
    tensorModel C L A - tensorModel C L' A = tensorModel C (L-L') A := by
  funext x
  have he (i) : (L-L') i = L i - L' i := rfl
  simp only [tensorModel, Pi.sub_apply,he,Matrix.mulVec_sub,dotProduct_sub]

theorem tensorModel_sub_A (A' : Coord m (P ∪ E)ᶜ → Mat r) :
    tensorModel C L A - tensorModel C L A' = tensorModel C L (A-A') := by
  funext x
  simp only [tensorModel, Pi.sub_apply,Matrix.sub_mulVec,dotProduct_sub]

end SimApprox
end
end

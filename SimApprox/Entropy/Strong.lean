module

public import SimApprox.Entropy.Marginal

/-! # Strong subadditivity for a pure four-factor array

The test X on A and B is lifted to A, B and C by adjoining the identity
on C. Each of the four squared norms in the variational objective is
unchanged. This proves the required entropy inequality without assuming
invertibility of any reduced state.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Finset

variable {F I J K L : Type} [RCLike F]

/-- Adjoin the identity on the third row index. -/
def liftTest (K : Type) [DecidableEq K] (X : Matrix (I × J) (I × J) F) :
    Matrix (I × (J × K)) (I × (J × K)) F :=
  Matrix.of fun i j => if j.2.2 = i.2.2 then X (i.1,i.2.1) (j.1,j.2.1) else 0

variable [DecidableEq K]

theorem liftTest_adj (K : Type) [DecidableEq K] (X : Matrix (I × J) (I × J) F) :
    (liftTest K X)ᴴ = liftTest K Xᴴ := by
  ext i j
  simp [liftTest,eq_comm]

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

omit [Fintype L] in
theorem liftTest_action (X : Matrix (I × J) (I × J) F) (W : Matrix (I × (J × K)) L F)
    (a : I) (b : J) (c : K) (d : L) :
    (liftTest K X * W) (a,b,c) d = ∑ i, ∑ j, X (a,b) (i,j) * W (i,j,c) d := by
  simp [liftTest,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]

omit [Fintype L] in
theorem liftTest_AB (X : Matrix (I × J) (I × J) F) (W : Matrix (I × (J × K)) L F) :
    X * entropyAB W = entropyAB (liftTest K X * W) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change (X * entropyAB W) (a,b) (c,d) = (liftTest K X * W) (a,b,c) d
  rw [liftTest_action,Matrix.mul_apply,Fintype.sum_prod_type]
  rfl

omit [DecidableEq K] in
theorem matrixSqF_entropyAB (W : Matrix (I × (J × K)) L F) :
    matrixSqF (entropyAB W) = matrixSqF W := by
  simp only [matrixSqF,Fintype.sum_prod_type,entropyAB,Matrix.of_apply]

variable [DecidableEq I]

omit [Fintype L] in
private theorem liftTest_marginal_apply (X : Matrix (I × J) (I × J) F)
    (W : Matrix (I × (J × K)) L F) (a : I) (b : J) (i j : I) (c : K) (d : L) :
    (X * copyLeft I (rightMarginal (entropyAB W))) (a,b) (i,j,c,d) =
      (liftTest K X * copyLeft I (rightMarginal W)) (a,b,c) (i,j,d) := by
  rw [liftTest_action,Matrix.mul_apply,Fintype.sum_prod_type]
  rfl

theorem liftTest_marginal (X : Matrix (I × J) (I × J) F) (W : Matrix (I × (J × K)) L F) :
    matrixSqF (X * copyLeft I (rightMarginal (entropyAB W))) =
      matrixSqF (liftTest K X * copyLeft I (rightMarginal W)) := by
  simp only [matrixSqF,Fintype.sum_prod_type,liftTest_marginal_apply]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sum_comm (s := univ (α := K))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := univ (α := K))]

theorem relativeTest_lift (W : Matrix (I × (J × K)) L F) (t : ℝ)
    (X : Matrix (I × J) (I × J) F) :
    relativeTest (entropyAB W) (copyLeft I (rightMarginal (entropyAB W))) t X =
      relativeTest W (copyLeft I (rightMarginal W)) t (liftTest K X) := by
  have he : entropyAB W - X * entropyAB W = entropyAB (W - liftTest K X * W) := by
    rw [liftTest_AB]
    rfl
  rw [relativeTest,relativeTest,matrixSqF_entropyAB,he,matrixSqF_entropyAB,
    liftTest_AB,matrixSqF_entropyAB,liftTest_adj,liftTest_marginal]

/-- Strong subadditivity, for real or complex coefficients and arbitrary
finite dimensions. The squared singular values can be unnormalized. -/
theorem strong_subadditivity [DecidableEq J] (W : Matrix (I × (J × K)) L F) :
    gramEntropy W + gramEntropy (entropyB W) ≤
      gramEntropy (entropyAB W) + gramEntropy (entropyBC W) :=
  marginal_entropy_le (entropyAB W) W (matrixSqF_entropyAB W)
    (fun t _ X => ⟨liftTest K X,(relativeTest_lift W t X).le⟩)

end SimApprox
end
end

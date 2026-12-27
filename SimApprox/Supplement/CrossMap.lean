module

public import SimApprox.Supplement.Cross

/-! # Left multiplication and the two crossed matrices

For each reshaping, a map on the first index acts on the row space by
the same map in each copy indexed by the other row coordinate.
-/

@[expose] public section
noncomputable section
namespace SimApprox

variable {I I' J K L F : Type} [RCLike F] [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem rank_crossA_mul (D : Matrix I' I F) (M : Matrix I (K × (J × L)) F) :
    (crossA (D * M)).rank ≤ (crossA M).rank := by
  classical
  let P : Matrix (I' × J) (I × J) F :=
    Matrix.of fun p q => if q.2 = p.2 then D p.1 q.1 else 0
  have he : crossA (D * M) = P * crossA M := by
    ext p q
    simp [crossA,P,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]
  rw [he]
  exact Matrix.rank_mul_le_right _ _

theorem rank_crossB_mul (D : Matrix I' I F) (M : Matrix I (K × (J × L)) F) :
    (crossB (D * M)).rank ≤ (crossB M).rank := by
  classical
  let P : Matrix (I' × K) (I × K) F :=
    Matrix.of fun p q => if q.2 = p.2 then D p.1 q.1 else 0
  have he : crossB (D * M) = P * crossB M := by
    ext p q
    simp [crossB,P,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]
  rw [he]
  exact Matrix.rank_mul_le_right _ _

theorem matrixSqF_crossA (M : Matrix I (K × (J × L)) F) :
    matrixSqF (crossA M) = matrixSqF M := by
  simp only [matrixSqF,crossA,Fintype.sum_prod_type,Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem matrixSqF_crossB (M : Matrix I (K × (J × L)) F) :
    matrixSqF (crossB M) = matrixSqF M := by
  simp only [matrixSqF,crossB,Fintype.sum_prod_type,Matrix.of_apply]

end SimApprox
end
end

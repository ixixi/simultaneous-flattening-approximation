module

public import SimApprox.Singular.Cap

/-! # Four blocks for strong subadditivity

Write the blocks in the order A, B, C, D. The matrix W carries ABC on
the rows and D on the columns. The other three cuts use the same entries.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Real

variable {F I J K L : Type}

/-- Entropy of the unnormalized squared singular values. -/
def gramEntropy [RCLike F] [Fintype I] [Fintype J] [DecidableEq I]
    (M : Matrix I J F) : ℝ :=
  ∑ i, -(singularSq M i * log (singularSq M i))

def entropyAB (W : Matrix (I × (J × K)) L F) : Matrix (I × J) (K × L) F :=
  Matrix.of fun p q => W (p.1,p.2,q.1) q.2

def entropyBC (W : Matrix (I × (J × K)) L F) : Matrix (J × K) (I × L) F :=
  Matrix.of fun p q => W (q.1,p.1,p.2) q.2

def entropyB (W : Matrix (I × (J × K)) L F) : Matrix J (I × (K × L)) F :=
  Matrix.of fun j q => W (q.1,j,q.2.1) q.2.2

end SimApprox
end
end

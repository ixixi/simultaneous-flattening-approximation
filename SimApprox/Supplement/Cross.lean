module

public import SimApprox.Distance

/-! # The four groups determined by two cuts

The first index is the intersection. K and J are the two relative
complements, and L indexes the axes outside both cuts.
-/

@[expose] public section
noncomputable section
namespace SimApprox

variable {I J K L F : Type}

def crossA (M : Matrix I (K × (J × L)) F) : Matrix (I × J) (K × L) F :=
  Matrix.of fun p q => M p.1 (q.1,p.2,q.2)

def crossB (M : Matrix I (K × (J × L)) F) : Matrix (I × K) (J × L) F :=
  Matrix.of fun p q => M p.1 (p.2,q.1,q.2)

end SimApprox
end
end

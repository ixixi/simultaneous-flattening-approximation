module

public import SimApprox.Cut.RowMap

/-! # Zero padding to a common local dimension -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

/-- Include each local space as the first coordinates of dimension n.
The product map preserves the inner product even for zero-dimensional factors. -/
theorem padding_frame {F : Type} [RCLike F] {d n : ℕ} {b : Fin d → ℕ}
    (hb : ∀ i, b i ≤ n) :
    ∃ D : (i : Fin d) → Matrix (Fin n) (Fin (b i)) F,
      (rowMap (b := b) (c := fun _ => n) D)ᴴ * rowMap (b := b) (c := fun _ => n) D = 1 := by
  let D (i : Fin d) : Matrix (Fin n) (Fin (b i)) F :=
    Matrix.of fun u v => if u = Fin.castLE (hb i) v then 1 else 0
  refine ⟨D, rowMap_frame D ?_⟩
  intro i
  ext u v
  simp [D, Matrix.mul_apply, Matrix.one_apply, eq_comm]

end SimApprox
end
end

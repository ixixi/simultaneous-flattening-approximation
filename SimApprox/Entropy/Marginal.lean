module

public import SimApprox.Entropy.Variational
public import SimApprox.Entropy.Coordinates

/-! # A factor of a marginal density matrix

For a matrix W with rows labelled by A × B, move A to the columns and
repeat the resulting factor along a block diagonal indexed by A. This
realizes the comparison state with identity on A. The support condition
follows from the sum of squared row norms over A.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Finset Real

variable {F A B C D E G : Type}

/-- Factor of the state obtained by keeping only the second row index. -/
def rightMarginal (W : Matrix (A × B) D F) : Matrix B (A × D) F :=
  Matrix.of fun b z => W (z.1,b) z.2

/-- Identity on A tensored with the given matrix. -/
def copyLeft (A : Type) [DecidableEq A] [Zero F] (M : Matrix B C F) :
    Matrix (A × B) (A × C) F :=
  Matrix.of fun i j => if i.1 = j.1 then M i.2 j.2 else 0

variable [RCLike F] [DecidableEq A]

theorem copyLeft_adj (A : Type) [DecidableEq A] (M : Matrix B C F) :
    (copyLeft A M)ᴴ = copyLeft A Mᴴ := by
  ext i j
  simp [copyLeft,eq_comm]

theorem copyLeft_action [Fintype A] [Fintype C] (M : Matrix B C F)
    (W : Matrix (A × C) D F) (i : A × B) (d : D) :
    (copyLeft A M * W) i d = ∑ c, M i.2 c * W (i.1,c) d := by
  simp [copyLeft,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel]

theorem copyLeft_mul (A : Type) [DecidableEq A] [Fintype A] [Fintype C]
    (M : Matrix B C F) (N : Matrix C D F) :
    copyLeft A M * copyLeft A N = copyLeft A (M*N) := by
  ext i j
  rw [copyLeft_action]
  by_cases he : i.1 = j.1 <;> simp [copyLeft,Matrix.mul_apply,he]

theorem copyLeft_diagonal (A : Type) [DecidableEq A] [DecidableEq B] (q : B → F) :
    copyLeft A (diagonal q) = diagonal (fun i : A × B => q i.2) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases ha : a = c <;> simp [copyLeft,diagonal_apply,ha]

theorem copyLeft_one (A : Type) [DecidableEq A] [DecidableEq B] :
    copyLeft A (1 : Matrix B B F) = 1 := by
  simpa using copyLeft_diagonal A (fun _ : B => (1:F))

variable [Fintype A] [Fintype B] [Fintype D] [Fintype E] [Fintype G]
  [DecidableEq B] [DecidableEq E] [DecidableEq G]

theorem GramBasis.copy (A : Type) [DecidableEq A] [Fintype A]
    {W : Matrix B D F} {U : Matrix B E F} {p : E → ℝ} (h : GramBasis W U p) :
    GramBasis (copyLeft A W) (copyLeft A U) (fun i => p i.2) := by
  constructor
  · rw [copyLeft_adj,copyLeft_mul,h.orth,copyLeft_one]
  · rw [copyLeft_adj,copyLeft_mul,h.full,copyLeft_one]
  rw [copyLeft_adj,copyLeft_mul,copyLeft_adj,copyLeft_mul,h.diag,copyLeft_diagonal]

variable {W : Matrix (A × B) D F} {U : Matrix (A × B) E F} {V : Matrix B G F}
  {p : E → ℝ} {q : G → ℝ}

theorem marginal_row_mass (g : GramBasis (rightMarginal W) V q) (i : G) :
    (∑ a, ∑ j, ‖((copyLeft A V)ᴴ * W) (a,i) j‖^2) = q i := by
  rw [← diagonal_row_energy _ g.diag i,Fintype.sum_prod_type,copyLeft_adj]
  refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  rw [copyLeft_action]
  rfl

theorem marginal_support (g : GramBasis (rightMarginal W) V q)
    (i : A × G) (hi : q i.2 = 0) : ∑ j, ‖((copyLeft A V)ᴴ * W) i j‖^2 = 0 := by
  apply le_antisymm _ (sum_nonneg fun _ _ => sq_nonneg _)
  rw [← hi,← marginal_row_mass g]
  exact single_le_sum (f := fun a => ∑ j, ‖((copyLeft A V)ᴴ * W) (a,i.2) j‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i.1)

theorem marginal_relativeEntropy (h : GramBasis W U p) (g : GramBasis (rightMarginal W) V q) :
    basisRelativeEntropy U (copyLeft A V) p (fun i => q i.2) =
      (∑ j, p j * log (p j)) - ∑ i, q i * log (q i) := by
  rw [basisRelativeEntropy_eq h (g.copy A),Fintype.sum_prod_type,sum_comm (s := univ (α := A))]
  congr 1
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [← Finset.sum_mul,marginal_row_mass g]


/-- Conditional entropy comparison from a lift of test matrices. -/
theorem marginal_entropy_le {B' D' : Type} [Fintype B'] [DecidableEq B'] [Fintype D']
    (W : Matrix (A × B) D F) (Y : Matrix (A × B') D' F)
    (hm : matrixSqF W = matrixSqF Y)
    (htest : ∀ t : ℝ, 0 < t → ∀ X, ∃ Z,
      relativeTest W (copyLeft A (rightMarginal W)) t X ≤
        relativeTest Y (copyLeft A (rightMarginal Y)) t Z) :
    gramEntropy Y + gramEntropy (rightMarginal W) ≤
      gramEntropy W + gramEntropy (rightMarginal Y) := by
  obtain ⟨U,h⟩ := exists_gramBasis W
  obtain ⟨V,g⟩ := exists_gramBasis (rightMarginal W)
  obtain ⟨U',h'⟩ := exists_gramBasis Y
  obtain ⟨V',g'⟩ := exists_gramBasis (rightMarginal Y)
  have he := basisRelativeEntropy_le h (g.copy A) h' (g'.copy A)
    (marginal_support g) (marginal_support g') hm htest
  rw [marginal_relativeEntropy h g,marginal_relativeEntropy h' g'] at he
  simp only [gramEntropy,sum_neg_distrib]
  linarith only [he]

end SimApprox
end
end

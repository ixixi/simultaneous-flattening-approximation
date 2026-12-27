module

public import SimApprox.Cut.Projection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Orthonormal frames and projection errors

A matrix of rank r can be encoded in r row coordinates. The decoder
is an isometry and the encoder is its conjugate transpose. All estimates
use sums of squared coordinate norms. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {I J L K : Type} [RCLike K] [Fintype I] [Fintype J] [Fintype L]

/-- Use an orthonormal basis of the column space as the decoder.
In rank zero it has no columns. -/
theorem exists_column_frame (Z : Matrix I J K) :
    ∃ (r : ℕ) (D : Matrix I (Fin r) K), r ≤ Z.rank ∧ Dᴴ * D = 1 ∧ D * Dᴴ * Z = Z := by
  classical
  let e := (EuclideanSpace.equiv I K).symm.toLinearEquiv
  let W := LinearMap.range Z.mulVecLin
  let U := W.map e.toLinearMap
  let b := stdOrthonormalBasis K U
  let f := e.symm.toLinearMap.comp U.subtype
  let D := Matrix.of fun i j => f (b j) i
  have hinner (x y : U) : inner K x y = star (f x) ⬝ᵥ f y := by
    change inner K x.val y.val = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hr : Module.finrank K U = Z.rank :=
    (e.submoduleMap W).finrank_eq.symm.trans Z.finrank_range_mulVecLin
  refine ⟨Module.finrank K U, D, hr.le, ?_, ?_⟩
  · ext i j
    rw [Matrix.one_apply, ← orthonormal_iff_ite.mp b.orthonormal i j, hinner]
    rfl
  rw [Matrix.mul_assoc]
  ext i j
  have hj : Z.col j ∈ W := ⟨Pi.single j 1, Z.mulVec_single_one j⟩
  let x : U := ⟨e (Z.col j), Z.col j, hj, rfl⟩
  have hx : f x = Z.col j := e.symm_apply_apply _
  have hcoeff (a) : (Dᴴ * Z) a j = inner K (b a) x := by
    rw [hinner, hx]
    rfl
  have hexp := congrArg f (b.sum_repr' x)
  rw [map_sum, hx] at hexp
  rw [Matrix.mul_apply]
  simp only [hcoeff, mul_comm (D i _)]
  simpa only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] using! congrFun hexp i

private theorem matrixSqF_trace (M : Matrix I J K) :
    (matrixSqF M : K) = (Mᴴ * M).trace := by
  rw [matrixSqF, Finset.sum_comm, Matrix.trace]
  simp only [RCLike.ofReal_sum, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, RCLike.ofReal_pow]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    (RCLike.mul_conj (M i j)).symm.trans (mul_comm _ _)

/-- Decoding each column by an orthonormal frame preserves its total energy. -/
theorem matrixSqF_frame [DecidableEq I] (D : Matrix J I K) (h : Dᴴ * D = 1)
    (M : Matrix I L K) : matrixSqF (D * M) = matrixSqF M := by
  apply RCLike.ofReal_injective (K := K)
  rw [matrixSqF_trace, matrixSqF_trace, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ, h, Matrix.one_mul]

private theorem matrixSqF_orthogonal_add (A B : Matrix I J K) (h : Aᴴ * B = 0) :
    matrixSqF (A + B) = matrixSqF A + matrixSqF B := by
  have hh : Bᴴ * A = 0 := by
    simpa using congrArg Matrix.conjTranspose h
  apply RCLike.ofReal_injective (K := K)
  rw [RCLike.ofReal_add, matrixSqF_trace, matrixSqF_trace, matrixSqF_trace,
    Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    h, hh, add_zero, zero_add, Matrix.trace_add]

private theorem matrixSqF_projected (P : Matrix I I K) (hs : Pᴴ = P) (hp : P * P = P)
    (X Z : Matrix I J K) (hz : P * Z = Z) :
    matrixSqF (X - Z) = matrixSqF (X - P * X) + matrixSqF (P * X - Z) := by
  have h : (X - P * X)ᴴ * (P * X - Z) = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hs,
      Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_sub P, ← Matrix.mul_assoc P P, hp, hz,
      sub_self]
  simpa only [sub_add_sub_cancel] using matrixSqF_orthogonal_add _ _ h

private theorem matrixSqF_projection_le (P : Matrix I I K) (hs : Pᴴ = P) (hp : P * P = P)
    (X : Matrix I J K) : matrixSqF (P * X) ≤ matrixSqF X := by
  have h := matrixSqF_projected P hs hp X 0 (Matrix.mul_zero P)
  rw [sub_zero, sub_zero] at h
  exact le_of_le_of_eq (le_add_of_nonneg_left (matrixSqF_nonneg _)) h.symm

/-- The adjoint of a frame is a contraction on every column. -/
theorem matrixSqF_adjoint_frame [DecidableEq I] (D : Matrix J I K) (h : Dᴴ * D = 1)
    (M : Matrix J L K) : matrixSqF (Dᴴ * M) ≤ matrixSqF M := by
  rw [← matrixSqF_frame D h (Dᴴ * M), ← Matrix.mul_assoc]
  apply matrixSqF_projection_le
  · simp
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ, h, Matrix.one_mul]

/-- A projection that fixes Z charges at most its squared error relative
to X, independently of the approximation Y obtained on earlier axes. -/
theorem matrixSqF_projection_step (P : Matrix I I K) (hs : Pᴴ = P) (hp : P * P = P)
    (X Y Z : Matrix I J K) (hz : P * Z = Z) :
    matrixSqF (X - P * Y) ≤ matrixSqF (X - Z) + matrixSqF (X - Y) := by
  rw [matrixSqF_projected P hs hp X (P * Y) (by rw [← Matrix.mul_assoc, hp]),
    matrixSqF_projected P hs hp X Z hz, ← Matrix.mul_sub]
  exact add_le_add (le_add_of_nonneg_right (matrixSqF_nonneg _))
    (matrixSqF_projection_le P hs hp _)

end SimApprox
end
end

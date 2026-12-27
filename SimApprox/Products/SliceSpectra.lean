module

public import SimApprox.Extract.SliceFamily
public import SimApprox.Singular.Basis

/-! # The singular values of the concatenated slices

The right frame is transposed in the reference factorization. Its
transpose has orthonormal rows even in the complex case.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {I J K F : Type} [RCLike F] [Fintype I] [Fintype J] [Fintype K]
  {r q : ℕ} {b : Fin q → ℕ}

theorem singularValue_of_gram_eq [DecidableEq I] {A : Matrix I J F} {B : Matrix I K F}
    (h : A * Aᴴ = B * Bᴴ) : singularValue A = singularValue B := by
  have he : singularSq A = singularSq B := by
    let f (X : {M : Matrix I I F // M.IsHermitian}) := X.property.eigenvalues₀
    exact congrArg f (show (⟨A * Aᴴ,isHermitian_mul_conjTranspose_self A⟩ :
      {M : Matrix I I F // M.IsHermitian}) = ⟨B * Bᴴ,isHermitian_mul_conjTranspose_self B⟩
      from Subtype.ext h)
  funext k
  simp only [singularValue,he]

omit [Fintype I] in
theorem gram_mul_frame_transpose (U : Matrix I (Fin r) F)
    (L : Matrix J (Fin r) F) (hL : Lᴴ * L = 1) :
    U * Lᵀ * (U * Lᵀ)ᴴ = U * Uᴴ := by
  have ht : Lᵀ * Lᵀᴴ = 1 := by
    have h := congrArg Matrix.transpose hL
    rw [Matrix.transpose_mul,Matrix.transpose_one] at h
    exact h
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Lᵀ,ht,Matrix.one_mul]

def sliceStack (U : Matrix (FullIdx b) (Fin r) F) (i : Fin q) :
    Matrix (Coord b {i}ᶜ) (Fin (b i) × Fin r) F :=
  Matrix.of fun u p => siteSlice U i p.1 u p.2

theorem sliceStack_gram (U : Matrix (FullIdx b) (Fin r) F)
    (L : Matrix J (Fin r) F) (hL : Lᴴ * L = 1) (i : Fin q) :
    moveBlock {i} (U * Lᵀ) * (moveBlock {i} (U * Lᵀ))ᴴ =
      sliceStack U i * (sliceStack U i)ᴴ := by
  ext u v
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type,
    Finset.sum_comm,← (singletonCoord b i).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (fun M => M u v) (gram_mul_frame_transpose (siteSlice U i a) L hL)

/-- Equality includes the zero-padded tail. -/
theorem sliceStack_singularValue (U : Matrix (FullIdx b) (Fin r) F)
    (L : Matrix J (Fin r) F) (hL : Lᴴ * L = 1) (i : Fin q) :
    singularValue (moveBlock {i} (U * Lᵀ)) = singularValue (sliceStack U i) :=
  singularValue_of_gram_eq (sliceStack_gram U L hL i)

end SimApprox
end
end

module

public import SimApprox.Extract.Bounded
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! # Hilbert coordinates and Schmidt rank

A Schmidt expansion across a cut is a sum of ordinary products of
vectors on its two sides, over the original field. Orthonormal changes
of the individual coordinates preserve both the norm and every rank. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {d : ℕ} {m : Fin d → ℕ} {F : Type} [RCLike F]

/-- An expansion into k separated terms across S. The column-side
coefficients enter without complex conjugation. -/
def HasSchmidtExpansion (S : Finset (Fin d)) (X : Arr F m) (k : ℕ) : Prop :=
  ∃ (u : Fin k → Coord m S → F) (v : Fin k → Coord m Sᶜ → F),
    ∀ a, X a = ∑ j, u j ((split_equiv m S a).1) * v j ((split_equiv m S a).2)

/-- The smallest length of a separated expansion is exactly the matrix
rank of the flattening. The statement includes zero and trivial cuts. -/
theorem schmidt_rank_min (S : Finset (Fin d)) (X : Arr F m) :
    IsLeast {k : ℕ | HasSchmidtExpansion S X k} (flat S X).rank := by
  let M := flat S X
  constructor
  · obtain ⟨r, D, hr, _, hfix⟩ := exists_column_frame M
    have he : r = M.rank := by
      apply le_antisymm hr
      rw [Matrix.mul_assoc] at hfix
      exact (congrArg Matrix.rank hfix).symm.trans_le ((Matrix.rank_mul_le_left D _).trans
        (D.rank_le_card_width.trans_eq (Fintype.card_fin _)))
    change HasSchmidtExpansion S X M.rank
    rw [← he]
    refine ⟨D.col, fun j v => (Dᴴ * M) j v, fun a => ?_⟩
    rw [Matrix.mul_assoc] at hfix
    exact (flat_apply_split S X a).symm.trans
      (congrArg (fun Z => Z (split_equiv m S a).1 (split_equiv m S a).2) hfix.symm)
  rintro k ⟨u, v, h⟩
  let A : Matrix (Coord m S) (Fin k) F := Matrix.of fun a j => u j a
  let B : Matrix (Fin k) (Coord m Sᶜ) F := Matrix.of fun j b => v j b
  have he : flat S X = A * B := by
    ext a b
    obtain ⟨x, hx⟩ := (split_equiv m S).surjective (a, b)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    exact (flat_apply_split S X x).trans (h x)
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (A.rank_le_card_width.trans_eq (Fintype.card_fin _))

/-- A rank bound is equivalent to the existence of an expansion with
that many terms, allowing zero terms. -/
theorem hasSchmidtExpansion_iff (S : Finset (Fin d)) (X : Arr F m) (k : ℕ) :
    HasSchmidtExpansion S X k ↔ (flat S X).rank ≤ k := by
  constructor
  · exact fun h => (schmidt_rank_min S X).2 h
  intro hk
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨u, v, h⟩ := (schmidt_rank_min S X).1
  refine ⟨Fin.append u (fun _ : Fin l => 0), Fin.append v (fun _ : Fin l => 0), fun a => ?_⟩
  rw [h, Fin.sum_univ_add]
  simp

/-- Each finite-dimensional factor has orthonormal Euclidean coordinates. -/
def axisCoordinates (F : Type) [RCLike F] (E : Fin d → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace F (E i)]
    [∀ i, FiniteDimensional F (E i)] (i : Fin d) :
    E i ≃ₗᵢ[F] EuclideanSpace F (Fin (Module.finrank F (E i))) :=
  (stdOrthonormalBasis F (E i)).repr

/-- Express the vectors of b in the coordinates of c. -/
def basisChange {E : Type} [NormedAddCommGroup E] [InnerProductSpace F E] {r s : ℕ}
    (b : OrthonormalBasis (Fin r) F E) (c : OrthonormalBasis (Fin s) F E) :
    Matrix (Fin s) (Fin r) F := Matrix.of fun i j => c.repr (b j) i

theorem basisChange_frame {E : Type} [NormedAddCommGroup E] [InnerProductSpace F E] {r s : ℕ}
    (b : OrthonormalBasis (Fin r) F E) (c : OrthonormalBasis (Fin s) F E) :
    (basisChange b c)ᴴ * basisChange b c = 1 := by
  ext i j
  rw [Matrix.one_apply, ← orthonormal_iff_ite.mp b.orthonormal i j,
    ← c.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- A product of coordinate isometries preserves all flattening ranks
by the inverse action of its adjoints. -/
theorem rank_flat_mapAxes_frame {m' : Fin d → ℕ}
    (D : ∀ i, Matrix (Fin (m' i)) (Fin (m i)) F)
    (hD : ∀ i, (D i)ᴴ * D i = 1) (S : Finset (Fin d)) (X : Arr F m) :
    (flat S (mapAxes D X)).rank = (flat S X).rank := by
  apply le_antisymm (rank_flat_mapAxes D S X)
  have h := rank_flat_mapAxes (fun i => (D i)ᴴ) S (mapAxes D X)
  rwa [mapAxes_frame_left D (rowMap_frame D hD)] at h

section Product

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {H : ι → Type}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace F (H i)]

/-- Coordinates on the full finite tensor product in the product basis.
The index type can also be a subset of the set of axes. -/
def tensorCoordinates (b : ∀ i, OrthonormalBasis (Fin (n i)) F (H i)) :
    PiTensorProduct F H ≃ₗ[F] ((i : ι) → Fin (n i)) → F :=
  (Basis.piTensorProduct (fun i => (b i).toBasis)).equivFun

/-- The coefficient of a pure tensor is the product of its local
coefficients, with the empty product equal to one. -/
theorem tensorCoordinates_tprod (b : ∀ i, OrthonormalBasis (Fin (n i)) F (H i))
    (x : ∀ i, H i) (a : ∀ i, Fin (n i)) :
    tensorCoordinates b (PiTensorProduct.tprod F x) a = ∏ i, (b i).repr (x i) (a i) := by
  simp only [tensorCoordinates, Module.Basis.equivFun_apply,
    Basis.piTensorProduct_repr_tprod_apply, OrthonormalBasis.coe_toBasis_repr_apply]

/-- The Euclidean inner product of the coefficient vectors agrees with
the defining Hilbert tensor product pairing on pure tensors. -/
theorem tensorCoordinates_inner_tprod [DecidableEq ι] (b : ∀ i, OrthonormalBasis (Fin (n i)) F (H i))
    (x y : ∀ i, H i) :
    inner F (WithLp.toLp 2 (tensorCoordinates b (PiTensorProduct.tprod F x)))
      (WithLp.toLp 2 (tensorCoordinates b (PiTensorProduct.tprod F y))) =
      ∏ i, inner F (x i) (y i) := by
  classical
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h (i : ι) : inner F (x i) (y i) =
      ∑ j, (b i).repr (y i) j * star ((b i).repr (x i) j) := by
    rw [← (b i).repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  simp only [h, Fintype.prod_sum, Finset.prod_mul_distrib, dotProduct, Pi.star_apply,
    tensorCoordinates_tprod, star_prod]

end Product

section Coordinates

variable {E : Fin d → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace F (E i)] {m' : Fin d → ℕ}

/-- The squared norm in Euclidean product coordinates is precisely
the sum of squared moduli used for arrays. -/
theorem tensorCoordinates_sqF (b : ∀ i, OrthonormalBasis (Fin (m i)) F (E i))
    (X : PiTensorProduct F E) :
    ‖WithLp.toLp 2 (tensorCoordinates b X)‖ ^ 2 = sqF (tensorCoordinates b X) :=
  EuclideanSpace.norm_sq_eq _

/-- Replacing the bases acts by the individual change matrices on
the coordinates of an arbitrary tensor. -/
theorem tensorCoordinates_change (b : ∀ i, OrthonormalBasis (Fin (m i)) F (E i))
    (c : ∀ i, OrthonormalBasis (Fin (m' i)) F (E i)) (X : PiTensorProduct F E) :
    tensorCoordinates c X =
      mapAxes (fun i => basisChange (b i) (c i)) (tensorCoordinates b X) := by
  let B := Basis.piTensorProduct (fun i => (b i).toBasis)
  funext a
  have he (u : FullIdx m) : tensorCoordinates c (B u) a =
      ∏ i, basisChange (b i) (c i) (a i) (u i) := by
    simp only [B, Basis.piTensorProduct_apply, tensorCoordinates_tprod,
      OrthonormalBasis.coe_toBasis, basisChange, Matrix.of_apply]
  conv_lhs => rw [← B.sum_repr X]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he, mapAxes]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_comm]
  rfl

/-- Both the squared Frobenius norm and every flattening rank are
independent of the local orthonormal bases. -/
theorem tensorCoordinates_invariant (b : ∀ i, OrthonormalBasis (Fin (m i)) F (E i))
    (c : ∀ i, OrthonormalBasis (Fin (m' i)) F (E i)) (X : PiTensorProduct F E) :
    sqF (tensorCoordinates c X) = sqF (tensorCoordinates b X) ∧
    ∀ S : Finset (Fin d), (flat S (tensorCoordinates c X)).rank =
      (flat S (tensorCoordinates b X)).rank := by
  rw [tensorCoordinates_change b c]
  have h := fun i => basisChange_frame (b i) (c i)
  exact ⟨sqF_frame _ (rowMap_frame _ h) _, fun S => rank_flat_mapAxes_frame _ h S _⟩

/-- Coordinates on the tensor product of the axes in S. -/
def blockCoordinates (b : ∀ i, OrthonormalBasis (Fin (m i)) F (E i))
    (S : Finset (Fin d)) :
    PiTensorProduct F (fun i : {j // j ∈ S} => E i.val) ≃ₗ[F] (Coord m S → F) :=
  tensorCoordinates (n := fun i : {j // j ∈ S} => m i.val)
    (H := fun i => E i.val) (fun i => b i.val)

/-- The empty block is a copy of the scalar field. -/
def emptyBlockCoordinates (b : ∀ i, OrthonormalBasis (Fin (m i)) F (E i)) :
    PiTensorProduct F (fun i : {j // j ∈ (∅ : Finset (Fin d))} => E i.val) ≃ₗ[F] F := by
  letI : Unique (Coord m ∅) :=
    ⟨⟨fun i => (Finset.notMem_empty _ i.property).elim⟩,
      fun _ => funext fun i => (Finset.notMem_empty _ i.property).elim⟩
  exact (blockCoordinates b ∅).trans (LinearEquiv.funUnique _ _ _)

/-- The separated factors may be taken in the actual tensor products
of the two blocks, including when either block is empty. -/
theorem tensor_schmidt_iff (b : ∀ i, OrthonormalBasis (Fin (m i)) F (E i))
    (X : PiTensorProduct F E) (S : Finset (Fin d)) (k : ℕ) :
    (flat S (tensorCoordinates b X)).rank ≤ k ↔
      ∃ (u : Fin k → PiTensorProduct F (fun i : {j // j ∈ S} => E i.val))
        (v : Fin k → PiTensorProduct F (fun i : {j // j ∈ Sᶜ} => E i.val)),
        ∀ a, tensorCoordinates b X a =
          ∑ j, blockCoordinates b S (u j) (split_equiv m S a).1 *
               blockCoordinates b Sᶜ (v j) (split_equiv m S a).2 := by
  rw [← hasSchmidtExpansion_iff]
  constructor
  · rintro ⟨u, v, h⟩
    refine ⟨fun j => (blockCoordinates b S).symm (u j),
      fun j => (blockCoordinates b Sᶜ).symm (v j), fun a => ?_⟩
    simpa only [LinearEquiv.apply_symm_apply] using h a
  rintro ⟨u, v, h⟩
  exact ⟨fun j => blockCoordinates b S (u j), fun j => blockCoordinates b Sᶜ (v j), h⟩

end Coordinates

end SimApprox
end
end

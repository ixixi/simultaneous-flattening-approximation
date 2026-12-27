module

public import SimApprox.Extract.SliceSequence

/-! # The Moore–Penrose choice of the local right multipliers

The reference slice has full column rank. Its Gram matrix gives a left
inverse satisfying the four Moore–Penrose identities. The resulting
least-squares fit retains the error budget of any given local fit.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix
open scoped ComplexOrder

variable {I F : Type} [RCLike F] [Fintype I] {r n q : ℕ} {δ R ε η : ℝ}

/-- Formula for the Moore–Penrose inverse on matrices of full column rank. -/
def sliceDagger (X : Matrix I (Fin r) F) : Matrix (Fin r) I F := (Xᴴ * X)⁻¹ * Xᴴ

variable {X : Matrix I (Fin r) F} (hx : SliceLower X δ) (hδ : 0 < δ)

include hx hδ in
theorem SliceLower.dagger_left : sliceDagger X * X = 1 := by
  have hu : IsUnit (Xᴴ * X) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective (Xᴴ * X).mulVecLin
    rw [LinearMap.injective_iff_surjective,← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_range_mulVecLin, Matrix.rank_conjTranspose_mul_self,
      ← Matrix.finrank_range_mulVecLin,hx.finrank_range hδ,Module.finrank_pi,Fintype.card_fin]
  rw [sliceDagger,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]

theorem sliceDagger_hermitian (X : Matrix I (Fin r) F) :
    (X * sliceDagger X)ᴴ = X * sliceDagger X := by
  simp only [sliceDagger,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_nonsing_inv,Matrix.mul_assoc]

include hx hδ

theorem SliceLower.moore_penrose :
    X * sliceDagger X * X = X ∧ sliceDagger X * X * sliceDagger X = sliceDagger X ∧
    (X * sliceDagger X)ᴴ = X * sliceDagger X ∧
    (sliceDagger X * X)ᴴ = sliceDagger X * X := by
  rw [Matrix.mul_assoc X,hx.dagger_left hδ,Matrix.mul_one,Matrix.one_mul,Matrix.conjTranspose_one]
  exact ⟨rfl,rfl,sliceDagger_hermitian X,rfl⟩

theorem SliceLower.dagger_idem :
    X * sliceDagger X * (X * sliceDagger X) = X * sliceDagger X := by
  rw [← Matrix.mul_assoc,(hx.moore_penrose hδ).1]

/-- The Moore–Penrose choice minimizes the full squared residual. -/
theorem SliceLower.least_squares (Y : Matrix I (Fin r) F) (M : Matrix (Fin r) (Fin r) F) :
    matrixSqF (Y - X * (sliceDagger X * Y)) ≤ matrixSqF (Y - X * M) := by
  have hfix : X * sliceDagger X * (X * M) = X * M := by
    rw [← Matrix.mul_assoc,(hx.moore_penrose hδ).1]
  rw [← Matrix.mul_assoc]
  simpa only [sub_self,show matrixSqF (0 : Matrix I (Fin r) F) = 0 by simp [matrixSqF],
    add_zero] using matrixSqF_projection_step _ (sliceDagger_hermitian X) (hx.dagger_idem hδ)
      Y Y (X * M) hfix

theorem SliceLower.dagger_bound (Y : Matrix I (Fin r) F) :
    δ * matrixSqF (sliceDagger X * Y) ≤ 4 * matrixSqF Y := by
  let M := sliceDagger X * Y
  have hc : matrixSqF (X * M) ≤ matrixSqF Y := by
    have he := matrixSqF_projection_step _ (sliceDagger_hermitian X) (hx.dagger_idem hδ)
      0 Y 0 (Matrix.mul_zero _)
    simpa [M,Matrix.mul_assoc,matrixSqF] using he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by norm_num))
  change δ * matrixSqF M ≤ 4 * matrixSqF (X * M)
  rw [← matrixSqF_transpose M,← matrixSqF_transpose (X * M)]
  unfold matrixSqF
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact perturbed_slice_lower X X (η := 0) (by simpa using hδ.le)
    (by simp [matrixSqF]) hx (M.col j)

/-- In particular a good arbitrary fit differs little from the canonical one. -/
theorem SliceLower.dagger_change (Y : Matrix I (Fin r) F) (M : Matrix (Fin r) (Fin r) F) :
    δ * matrixSqF (sliceDagger X * Y - M) ≤ 4 * matrixSqF (Y - X * M) := by
  have h := hx.dagger_bound hδ (Y-X*M)
  rwa [Matrix.mul_sub,← Matrix.mul_assoc (sliceDagger X),hx.dagger_left hδ,Matrix.one_mul] at h

omit hx hδ

/-- Use the identity at exceptional sites where no lower bound is asserted. -/
def leastSquaresSlices (U : Matrix (FullIdx (fun _ : Fin q => n)) (Fin r) F)
    (a₀ : Fin n) (E : Finset (Fin q)) (i : Fin q) (a : Fin n) :=
  if i ∈ E then (1 : Matrix (Fin r) (Fin r) F)
  else sliceDagger (siteSlice U i a₀) * siteSlice U i a

variable {U : Matrix (FullIdx (fun _ : Fin q => n)) (Fin r) F}
    {a₀ : Fin n} {E : Finset (Fin q)} {M : Fin q → Fin n → Matrix (Fin r) (Fin r) F}

/-- All slice estimates, including the hypotheses of the pair commutator
estimate, hold for the Moore–Penrose choice with the original budgets. -/
theorem SliceRelations.least_squares (h : SliceRelations U a₀ E M δ R ε)
    (hδ : 0 < δ) (hu : matrixSqF U ≤ 4) (hR : 16 ≤ δ * R) :
    SliceRelations U a₀ E (leastSquaresSlices U a₀ E) δ R ε := by
  refine ⟨?_,h.leading,?_,?_,h.pair⟩
  · intro i
    unfold leastSquaresSlices
    split
    · rfl
    · exact (h.leading i ‹_›).dagger_left hδ
  · intro i hi a
    rw [leastSquaresSlices,ite_eq_right hi]
    apply le_of_mul_le_mul_left _ hδ
    refine ((h.leading i hi).dagger_bound hδ _).trans ?_
    have he := (siteSlice_sqF_le U i a).trans hu
    linarith only [he,hR]
  · intro i hi a
    rw [leastSquaresSlices,ite_eq_right hi]
    exact ((h.leading i hi).least_squares hδ _ (M i a)).trans (h.error i hi a)

/-- The canonical choice in the slice lemma, with a single moderate bound
and negligible commutator error over every active pair. -/
theorem reference_slices_moorePenrose {d : ℕ → ℕ} {ρ η : ℕ → ℝ}
    (hρ : IsScale ρ) (hr : 0 < r) (a₀ : Fin n)
    (a : ℕ) (hη : ∀ j, 0 ≤ η j) (hs : Small ρ η)
    (X : (j : ℕ) → Arr F (fun _ : Fin (d j) => n))
    (href : ∀ j, ReferenceCut r (X j) (ρ j ^ a)) (hcut : ∀ j, Cutwise r (X j) (η j)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (c : ℝ) (_ : 0 < c) (R ε B τ : ℕ → ℝ)
      (Y : (j : ℕ) → SliceStage (X (φ j)) r a₀ (ρ (φ j) ^ a) c (R j) (ε j)),
      Moderate (ρ ∘ φ) R ∧ Small (ρ ∘ φ) ε ∧
      Moderate (ρ ∘ φ) B ∧ Small (ρ ∘ φ) τ ∧
      ∀ j, (Y j).EntryBounds (B j) (τ j) ∧
        ∀ i ∉ (Y j).E, ∀ b, (Y j).M i b =
          sliceDagger (siteSlice (rowMap (Y j).D * (Y j).U) i a₀) *
            siteSlice (rowMap (Y j).D * (Y j).U) i b := by
  obtain ⟨c,hc,hblock⟩ := uniform_block_field F hr 2 n
  let δ := fun j => c * ρ j ^ a
  let R := fun j => sliceMatrixBound (δ j) (η j)
  let ε := fun j => sliceErrorBound (δ j) (η j)
  let B := fun j => 1 + Real.sqrt (R j)
  let τ := fun j => Real.sqrt
    (32 * ((n : ℝ) ^ 2 * R j ^ 2) * (ε j + ε j * R j) / δ j)
  obtain ⟨hR,hε,hB,hτ,hev⟩ := slice_scale_bounds hρ a n hc hs
  obtain ⟨j₀,hj₀⟩ := Filter.eventually_atTop.mp hev
  let φ := fun j => j₀ + j
  have hφ : StrictMono φ := fun _ _ hij => Nat.add_lt_add_left hij _
  have hstage (j : ℕ) :
      ∃ Y : SliceStage (X (φ j)) r a₀ (ρ (φ j) ^ a) c (R (φ j)) (ε (φ j)),
        Y.EntryBounds (B (φ j)) (τ (φ j)) ∧ ∀ i ∉ Y.E, ∀ b, Y.M i b =
          sliceDagger (siteSlice (rowMap Y.D * Y.U) i a₀) * siteSlice (rowMap Y.D * Y.U) i b := by
    obtain ⟨h₁,h₂⟩ := hj₀ (φ j) (Nat.le_add_right _ _)
    have hγ := pow_pos (hρ.pos (φ j)) a
    have hη' := hη (φ j)
    have hd := mul_pos hc hγ
    obtain ⟨P,e,L,V,D,Q,N,hp,hz,hl,hu,hmin,he,hq,hfit⟩ :=
      (href (φ j)).sliceFamily (hcut (φ j)) a₀ hγ hc hblock hη' h₁
    have hv : matrixSqF (rowMap Q * V) ≤ 4 :=
      (matrixSqF_frame _ (rowMap_frame Q hq) V).trans_le hu
    have hb : 16 ≤ δ (φ j) * R (φ j) := by
      unfold R sliceMatrixBound
      rw [mul_div_cancel₀ _ hd.ne']
      linarith only [hη']
    let Y : SliceStage (X (φ j)) r a₀ (ρ (φ j) ^ a) c (R (φ j)) (ε (φ j)) :=
      ⟨P,e,L,V,D,Q,_,hp,hz,hl,hu,hmin,he,hq,hfit.least_squares hd hv hb⟩
    have hr' : 0 ≤ R (φ j) := by unfold R sliceMatrixBound δ; positivity
    have he' : 0 ≤ ε (φ j) := by
      change 0 ≤ 2 * (η (φ j) + η (φ j) * R (φ j))
      positivity
    refine ⟨Y,Y.entry_bounds hd hr' he' h₂,?_⟩
    intro i hi b
    exact ite_eq_right hi
  choose Y hY using hstage
  exact ⟨φ,hφ,c,hc,R ∘ φ,ε ∘ φ,B ∘ φ,τ ∘ φ,Y,
    hR.subseq hφ,hε.subseq hφ,hB.subseq hφ,hτ.subseq hφ,hY⟩

end SimApprox
end
end

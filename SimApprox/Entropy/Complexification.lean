module

public import SimApprox.Entropy.Normalize

/-! # Complexifying a real state

A real orthogonal basis of left singular vectors is unitary after scalar
extension. The same sorted row energies therefore realize the minimum
error over complex competitors. Consecutive tails recover the individual
singular values and hence every cut entropy.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Finset

variable {I J : Type}

private theorem complex_adjoint (A : Matrix I J ℝ) :
    (Aᴴ).map Complex.ofRealHom = (A.map Complex.ofRealHom)ᴴ := by
  ext i j
  simp

private theorem complex_one [Fintype I] [DecidableEq I] :
    (1 : Matrix I I ℝ).map Complex.ofRealHom = 1 :=
  map_one Complex.ofRealHom.mapMatrix

variable [Fintype I] [DecidableEq I] [Fintype J]

private theorem complex_tail (A : Matrix I J ℝ) (k : ℕ) :
    (∑ i with k ≤ i.val, singularSq (A.map Complex.ofRealHom) i) =
      ∑ i with k ≤ i.val, singularSq A i := by
  obtain ⟨Q,hQ,hQ',hA⟩ := singular_basis A
  let U := Q.map Complex.ofRealHom
  let M := A.map Complex.ofRealHom
  have hu : Uᴴ * U = 1 := by
    unfold U
    rw [← complex_adjoint,← Matrix.map_mul,hQ,complex_one]
  have hu' : U * Uᴴ = 1 := by
    unfold U
    rw [← complex_adjoint,← Matrix.map_mul,hQ',complex_one]
  have hM : Uᴴ * M * (Uᴴ * M)ᴴ = diagonal (fun i => (singularSq A i : ℂ)) := by
    unfold U M
    rw [← complex_adjoint,← Matrix.map_mul,← complex_adjoint,← Matrix.map_mul,hA]
    ext i j
    by_cases h : i = j <;> simp [h]
  have hb := best_approximation M k
  simp_rw [singularValue_sq] at hb
  apply hb.unique
  constructor
  · obtain ⟨Y,hy,he⟩ := diagonal_tail_witness (w := singularSq A) k (Uᴴ * M) hM
    refine ⟨U * Y,(Matrix.rank_mul_le_right _ _).trans hy,?_⟩
    rw [← he,← matrixSqF_frame U hu,Matrix.mul_sub,← Matrix.mul_assoc,hu',Matrix.one_mul]
  rintro z ⟨Y,hy,rfl⟩
  have h := diagonal_tail_le (w := singularSq A) (Uᴴ * M) hM (singularSq_antitone A)
    (Uᴴ * Y) ((Matrix.rank_mul_le_right _ _).trans hy)
  have he : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose,hu']
  rwa [← Matrix.mul_sub,matrixSqF_frame _ he] at h


private theorem tail_difference {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    f i = (∑ j with i.val ≤ j.val, f j) - ∑ j with i.val+1 ≤ j.val, f j := by
  let s := univ.filter fun j : Fin d => i.val ≤ j.val
  have hs : s.erase i = univ.filter fun j : Fin d => i.val+1 ≤ j.val := by
    ext j
    simp only [s,mem_erase,mem_filter,mem_univ,true_and]
    omega
  rw [eq_sub_iff_add_eq,← hs]
  exact add_sum_erase s f (by simp [s])

theorem singularSq_complexify (A : Matrix I J ℝ) :
    singularSq (A.map Complex.ofRealHom) = singularSq A := by
  funext i
  rw [tail_difference (singularSq (A.map Complex.ofRealHom)) i,complex_tail,complex_tail]
  exact (tail_difference _ i).symm

theorem singularValue_complexify (A : Matrix I J ℝ) :
    singularValue (A.map Complex.ofRealHom) = singularValue A := by
  funext i
  simp only [singularValue,singularSq_complexify]

theorem gramEntropy_complexify (A : Matrix I J ℝ) :
    gramEntropy (A.map Complex.ofRealHom) = gramEntropy A := by
  simp only [gramEntropy,singularSq_complexify]

variable {d R : ℕ}

theorem cutError_complexify {m : Fin d → ℕ} (n : ℕ) (X : Arr ℝ m)
    (S : Finset (Fin d)) :
    cutError n (Complex.ofRealHom ∘ X) S = cutError n X S := by
  rw [cutError_singular_tail,cutError_singular_tail,
    show flat S (Complex.ofRealHom ∘ X) = (flat S X).map Complex.ofRealHom from rfl,
    singularValue_complexify]

theorem cutSpectrum_complexify (X : Arr ℝ (fun _ : Fin d => R)) (S : Finset (Fin d)) :
    cutSpectrum (Complex.ofRealHom ∘ X) S = cutSpectrum X S := by
  funext i
  exact congrFun (singularValue_complexify (flat S X)) i.val

/-- In particular, at Z = 1 the entropy of every bipartition is
unchanged when a real unit tensor is regarded as a complex one. -/
theorem spectralEntropy_complexify (X : Arr ℝ (fun _ : Fin d => R)) (S : Finset (Fin d))
    (Z : ℝ) :
    spectralEntropy (cutSpectrum (Complex.ofRealHom ∘ X) S) Z =
      spectralEntropy (cutSpectrum X S) Z := by
  rw [cutSpectrum_complexify]

end SimApprox
end
end

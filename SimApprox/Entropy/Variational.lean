module

public import SimApprox.Singular.Cap
public import SimApprox.Entropy.LogIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A variational formula for finite matrix resolvents

M and N are factors of the positive semidefinite matrices M Mᴴ and N Nᴴ.
Diagonalize the row Gram matrices on the two sides of a free matrix X.
The objective then separates into independent scalar quadratic expressions.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Finset Real

variable {F I J K E G : Type} [RCLike F]

private def quadraticScore (p q t : ℝ) (z y : F) : ℝ :=
  p * ‖z‖^2 - p * ‖z-y‖^2 + (1-t) * (p * ‖y‖^2) - q * ‖y‖^2

private theorem quadraticScore_eq {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 < t)
    (z y : F) :
    quadraticScore p q t z y =
      p * ‖z‖^2 * p / (q + t*p) - (q + t*p) * ‖(p/(q + t*p)) • z - y‖^2 := by
  rcases (add_nonneg hq (mul_nonneg ht.le hp)).eq_or_lt with h|h
  · have hp₀ : p = 0 := by
      by_contra hp'
      exact (h.not_lt (add_pos_of_nonneg_of_pos hq (mul_pos ht (hp.lt_of_ne (Ne.symm hp')))))
    have hq₀ : q = 0 := by simpa [hp₀] using h.symm
    simp [quadraticScore,hp₀,hq₀]
  unfold quadraticScore
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs]
  generalize hden : q + t*p = a at h ⊢
  rw [show q = a - t*p by linarith]
  field_simp [h.ne']
  ring

variable [Fintype I] [Fintype J] [Fintype K] [Fintype E] [Fintype G]

/-- A complete orthonormal eigenbasis of the row Gram matrix. The column
labels need not be the same type as the row labels. -/
structure GramBasis [DecidableEq I] [DecidableEq E] (M : Matrix I J F)
    (U : Matrix I E F) (p : E → ℝ) : Prop where
  orth : Uᴴ * U = 1
  full : U * Uᴴ = 1
  diag : (Uᴴ * M) * (Uᴴ * M)ᴴ = diagonal (fun i => (p i : F))

/-- The objective at a test matrix X. The linear term is written using
the polarization identity so no complex traces occur in the proof. -/
def relativeTest (M : Matrix I J F) (N : Matrix I K F) (t : ℝ) (X : Matrix I I F) : ℝ :=
  matrixSqF M - matrixSqF (M - X*M) + (1-t) * matrixSqF (X*M) - matrixSqF (Xᴴ*N)

section Basis
variable [DecidableEq I] [DecidableEq E]
  {M : Matrix I J F} {U : Matrix I E F} {p : E → ℝ}

theorem exists_gramBasis (M : Matrix I J F) :
    ∃ U : Matrix I (Fin (Fintype.card I)) F, GramBasis M U (singularSq M) := by
  obtain ⟨U,h₁,h₂,h₃⟩ := singular_basis M
  exact ⟨U,h₁,h₂,h₃⟩

theorem GramBasis.nonneg (h : GramBasis M U p) (j : E) : 0 ≤ p j :=
  (sum_nonneg fun _ _ => sq_nonneg _).trans_eq (diagonal_row_energy _ h.diag j)

omit [Fintype G] in
theorem GramBasis.sqF (h : GramBasis M U p) (X : Matrix G I F) (i : G) :
    ∑ j, ‖(X*M) i j‖^2 = ∑ a, p a * ‖(X*U) i a‖^2 := by
  have hm : X*M = (X*U)*(Uᴴ*M) := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc U,h.full,Matrix.one_mul]
  have he := diagonal_adjoint_energy _ h.diag (star ((X*U) i))
  rw [← Matrix.star_vecMul] at he
  rw [hm,Matrix.mul_apply_eq_vecMul]
  simpa only [Pi.star_apply,norm_star] using he

theorem GramBasis.energy (h : GramBasis M U p) (X : Matrix G I F) :
    matrixSqF (X*M) = ∑ i, ∑ a, p a * ‖(X*U) i a‖^2 :=
  sum_congr rfl fun i _ => h.sqF X i

theorem GramBasis.mass (h : GramBasis M U p) : ∑ a, p a = matrixSqF M := by
  have hh : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose,h.full]
  rw [← matrixSqF_frame _ hh]
  exact sum_congr rfl fun j _ => (diagonal_row_energy _ h.diag j).symm

end Basis


variable [DecidableEq I] [DecidableEq E] [DecidableEq G]
  {M : Matrix I J F} {N : Matrix I K F} {U : Matrix I E F} {V : Matrix I G F}
  {p : E → ℝ} {q : G → ℝ}

private theorem energy_left (h : GramBasis M U p) (g : GramBasis N V q)
    (X : Matrix I I F) :
    matrixSqF (X*M) = ∑ i, ∑ j, p j * ‖(Vᴴ * X * U) i j‖^2 := by
  have hh : (Vᴴ)ᴴ * Vᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose,g.full]
  rw [← matrixSqF_frame _ hh,← Matrix.mul_assoc,h.energy]

private theorem energy_right (h : GramBasis M U p) (g : GramBasis N V q)
    (X : Matrix I I F) :
    matrixSqF (Xᴴ*N) = ∑ i, ∑ j, q i * ‖(Vᴴ * X * U) i j‖^2 := by
  have he : Uᴴ * Xᴴ * V = (Vᴴ * X * U)ᴴ := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [energy_left g h,he,sum_comm]
  simp only [Matrix.conjTranspose_apply,norm_star]

private theorem relativeTest_eq (h : GramBasis M U p) (g : GramBasis N V q)
    (t : ℝ) (X : Matrix I I F) :
    relativeTest M N t X = ∑ i, ∑ j, quadraticScore (p j) (q i) t
      ((Vᴴ * U) i j) ((Vᴴ * X * U) i j) := by
  have h₁ := energy_left h g 1
  rw [Matrix.one_mul,Matrix.mul_one] at h₁
  have h₂ := energy_left h g (1-X)
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul] at h₂
  rw [relativeTest,h₁,h₂,energy_left h g,energy_right h g]
  simp only [quadraticScore,Matrix.sub_apply,Finset.mul_sum,sum_sub_distrib,sum_add_distrib]

/-- The resolvent value is a maximum, including when both compared
spectra have zero entries. -/
theorem relativeTest_max (h : GramBasis M U p) (g : GramBasis N V q)
    {t : ℝ} (ht : 0 < t) :
    IsGreatest (Set.range (relativeTest M N t))
      (∑ i, ∑ j, p j * ‖(Vᴴ * U) i j‖^2 * p j / (q i + t * p j)) := by
  constructor
  · let Y := Matrix.of fun (i : G) (j : E) =>
      (p j / (q i + t*p j)) • (Vᴴ * U) i j
    let X := V * Y * Uᴴ
    have he : Vᴴ * X * U = Y := by
      unfold X
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,g.orth,Matrix.one_mul,
        Matrix.mul_assoc,h.orth,Matrix.mul_one]
    refine ⟨X,?_⟩
    rw [relativeTest_eq h g,he]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [quadraticScore_eq (h.nonneg j) (g.nonneg i) ht]
    simp [Y]
  rintro _ ⟨X,rfl⟩
  rw [relativeTest_eq h g]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [quadraticScore_eq (h.nonneg j) (g.nonneg i) ht]
  exact sub_le_self _ (mul_nonneg (add_nonneg (g.nonneg i) (mul_nonneg ht.le (h.nonneg j)))
    (sq_nonneg _))

/-- Weight of a pair of eigenvectors. The first index belongs to the
second Gram matrix. -/
def overlapWeight (U : Matrix I E F) (V : Matrix I G F) (p : E → ℝ) (a : G × E) : ℝ :=
  p a.2 * ‖(Vᴴ * U) a.1 a.2‖^2

/-- Relative entropy in two complete eigenbases. Finiteness requires the
support condition in the comparison theorem. -/
def basisRelativeEntropy (U : Matrix I E F) (V : Matrix I G F) (p : E → ℝ) (q : G → ℝ) : ℝ :=
  ∑ i, ∑ j, overlapWeight U V p (i,j) * (log (p j) - log (q i))

omit [Fintype G] [DecidableEq G] in
theorem overlapWeight_row (h : GramBasis M U p) (V : Matrix I G F) (i : G) :
    ∑ j, overlapWeight U V p (i,j) = ∑ j, ‖(Vᴴ*M) i j‖^2 := (h.sqF Vᴴ i).symm

theorem overlapWeight_column (h : GramBasis M U p) (g : GramBasis N V q) (j : E) :
    ∑ i, overlapWeight U V p (i,j) = p j := by
  let Z := Vᴴ * U
  have he : Zᴴ * Z = 1 := by
    dsimp only [Z]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ,g.full,Matrix.mul_one,h.orth]
  have hd : Zᴴ * (Zᴴ)ᴴ = Matrix.diagonal (fun _ => ((1:ℝ):F)) := by
    rw [Matrix.conjTranspose_conjTranspose,he]
    simp
  have hs := diagonal_row_energy (w := fun _ => 1) _ hd j
  simp only [Matrix.conjTranspose_apply,norm_star] at hs
  change ∑ i, p j * ‖Z i j‖ ^ 2 = p j
  rw [← Finset.mul_sum,hs,mul_one]

theorem overlapWeight_mass (h : GramBasis M U p) (g : GramBasis N V q) :
    ∑ a, overlapWeight U V p a = matrixSqF M := by
  rw [Fintype.sum_prod_type,sum_comm,← h.mass]
  exact sum_congr rfl fun j _ => overlapWeight_column h g j

theorem basisRelativeEntropy_eq (h : GramBasis M U p) (g : GramBasis N V q) :
    basisRelativeEntropy U V p q =
      (∑ j, p j * log (p j)) - ∑ i, (∑ j, ‖(Vᴴ*M) i j‖^2) * log (q i) := by
  simp only [basisRelativeEntropy,mul_sub,sum_sub_distrib]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← Finset.sum_mul,overlapWeight_column h g]
  exact sum_congr rfl fun i _ => by rw [← Finset.sum_mul,overlapWeight_row h]

theorem overlapWeight_support (h : GramBasis M U p) (g : GramBasis N V q)
    (hs : ∀ i, q i = 0 → ∑ j, ‖(Vᴴ*M) i j‖^2 = 0)
    (a : G × E) (ha : overlapWeight U V p a ≠ 0) : 0 < p a.2 ∧ 0 < q a.1 := by
  have hw (i j) : 0 ≤ overlapWeight U V p (i,j) := mul_nonneg (h.nonneg j) (sq_nonneg _)
  have hp := (hw a.1 a.2).lt_of_ne (Ne.symm ha)
  constructor
  · exact hp.trans_le ((single_le_sum (fun i _ => hw i a.2) (mem_univ a.1)).trans_eq
      (overlapWeight_column h g a.2))
  apply (g.nonneg a.1).lt_of_ne
  intro hz
  exact ((hp.trans_le ((single_le_sum (fun j _ => hw a.1 j) (mem_univ a.2)).trans_eq
    (overlapWeight_row h V a.1))).ne' (hs a.1 hz.symm))

/-- Monotonicity of finite relative entropy under a comparison of the
variational objectives. Equal total mass cancels the reference term. -/
theorem basisRelativeEntropy_le
    {I' J' K' E' G' : Type} [Fintype I'] [Fintype J'] [Fintype K'] [Fintype E'] [Fintype G']
    [DecidableEq I'] [DecidableEq E'] [DecidableEq G']
    {M' : Matrix I' J' F} {N' : Matrix I' K' F} {U' : Matrix I' E' F} {V' : Matrix I' G' F}
    {p' : E' → ℝ} {q' : G' → ℝ}
    (h : GramBasis M U p) (g : GramBasis N V q)
    (h' : GramBasis M' U' p') (g' : GramBasis N' V' q')
    (hs : ∀ i, q i = 0 → ∑ j, ‖(Vᴴ*M) i j‖^2 = 0)
    (hs' : ∀ i, q' i = 0 → ∑ j, ‖(V'ᴴ*M') i j‖^2 = 0)
    (hm : matrixSqF M = matrixSqF M')
    (htest : ∀ t : ℝ, 0 < t → ∀ X, ∃ Y, relativeTest M N t X ≤ relativeTest M' N' t Y) :
    basisRelativeEntropy U V p q ≤ basisRelativeEntropy U' V' p' q' := by
  have he := (overlapWeight_mass h g).trans (hm.trans (overlapWeight_mass h' g').symm)
  have hc := log_sum_le_of_resolvent
    (p := fun a => p a.2) (q := fun a => q a.1)
    (x := fun a => p' a.2) (y := fun a => q' a.1)
    (overlapWeight_support h g hs) (overlapWeight_support h' g' hs') he
  simp only [Fintype.sum_prod_type,overlapWeight] at hc
  apply hc
  intro t ht
  obtain ⟨X,hX⟩ := (relativeTest_max h g ht).1
  obtain ⟨Y,hY⟩ := htest t ht X
  exact hX.symm.trans_le (hY.trans ((relativeTest_max h' g' ht).2 ⟨Y,rfl⟩))

end SimApprox
end
end

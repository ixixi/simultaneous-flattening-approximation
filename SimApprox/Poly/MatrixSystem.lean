module

public import SimApprox.Poly.Complex
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Fixed polynomial systems in matrix entries

The variable set, generator set and matrix indices are fixed independently
of the sequence. Polynomial dependence is over real coordinates throughout.
-/

@[expose] public section
noncomputable section
namespace SimApprox

open scoped Matrix

variable {σ l m n : Type*}

/-- Every entry is polynomial in the real and imaginary parts of the inputs. -/
def IsPolynomialMatrix (A : (σ → ℂ) → Matrix m n ℂ) : Prop :=
  ∀ i k, IsComplexPolynomial (fun x => A x i k)

namespace IsPolynomialMatrix

variable {A B : (σ → ℂ) → Matrix m n ℂ}

theorem const (M : Matrix m n ℂ) : IsPolynomialMatrix (σ := σ) (fun _ => M) :=
  fun i k => IsComplexPolynomial.const (M i k)

theorem add (hA : IsPolynomialMatrix A) (hB : IsPolynomialMatrix B) :
    IsPolynomialMatrix (fun x => A x + B x) :=
  fun i k => (hA i k).add (hB i k)

theorem sub (hA : IsPolynomialMatrix A) (hB : IsPolynomialMatrix B) :
    IsPolynomialMatrix (fun x => A x - B x) :=
  fun i k => (hA i k).sub (hB i k)

theorem smul {f : (σ → ℂ) → ℂ} (hA : IsPolynomialMatrix A) (hf : IsComplexPolynomial f) :
    IsPolynomialMatrix (fun x => f x • A x) :=
  fun i k => hf.mul (hA i k)

theorem mul [Fintype n] {D : (σ → ℂ) → Matrix n l ℂ}
    (hA : IsPolynomialMatrix A) (hD : IsPolynomialMatrix D) :
    IsPolynomialMatrix (fun x => A x * D x) := by
  intro i k
  simp only [Matrix.mul_apply]
  exact IsComplexPolynomial.sum (f := fun j x => A x i j * D x j k)
    Finset.univ (fun j _ => (hA i j).mul (hD j k))

theorem conjTranspose (hA : IsPolynomialMatrix A) :
    IsPolynomialMatrix (fun x => (A x)ᴴ) :=
  fun i k => (hA k i).conj

theorem submatrix {r c : Type*} (hA : IsPolynomialMatrix A) (rows : r → m) (cols : c → n) :
    IsPolynomialMatrix (fun x => (A x).submatrix rows cols) :=
  fun i k => hA (rows i) (cols k)

theorem pow [Fintype n] [DecidableEq n] {M : (σ → ℂ) → Matrix n n ℂ}
    (hM : IsPolynomialMatrix M) (d : ℕ) : IsPolynomialMatrix (fun x => M x ^ d) := by
  induction d with
  | zero => simpa only [pow_zero] using const (σ := σ) (1 : Matrix n n ℂ)
  | succ d ih => simpa only [pow_succ] using ih.mul hM

theorem det [Fintype n] [DecidableEq n] {M : (σ → ℂ) → Matrix n n ℂ}
    (hM : IsPolynomialMatrix M) : IsComplexPolynomial (fun x => (M x).det) := by
  simp only [Matrix.det_apply']
  refine IsComplexPolynomial.sum (f := fun π : Equiv.Perm n => fun x =>
    ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ i, M x (π i) i) Finset.univ (fun π _ => ?_)
  exact (IsComplexPolynomial.const _).mul
    (IsComplexPolynomial.prod (f := fun i x => M x (π i) i) Finset.univ
      (fun i _ => hM (π i) i))

/-- The chosen rows and columns are fixed. Repeated indices are allowed. -/
theorem minor [Fintype l] [DecidableEq l] (hA : IsPolynomialMatrix A)
    (rows : l → m) (cols : l → n) :
    IsComplexPolynomial (fun x => ((A x).submatrix rows cols).det) :=
  (hA.submatrix rows cols).det

end IsPolynomialMatrix

variable {κ : Type*} [Finite κ] [Fintype n] {ρ : ℕ → ℝ}

/-- Make a fixed finite family of approximate generators commute on one
subsequence. For any prescribed generators, negligible imaginary parts
can be corrected to zero at the same time. -/
theorem lift_commuting (hρ : IsScale ρ) (T : ℕ → κ → Matrix n n ℂ)
    (ht : ∀ a i k, Moderate ρ (fun j => ‖T j a i k‖))
    (hc : ∀ a b i k, Small ρ (fun j => ‖(T j a * T j b - T j b * T j a) i k‖))
    (S : Set κ) (hs : ∀ a ∈ S, ∀ i k, Small ρ (fun j => (T j a i k).im)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (U : ℕ → κ → Matrix n n ℂ),
      (∀ a i k, Small (ρ ∘ φ) (fun j => ‖U j a i k - T (φ j) a i k‖)) ∧
      (∀ j a b, Commute (U j a) (U j b)) ∧
      ∀ j a, a ∈ S → ∀ i k, (U j a i k).im = 0 := by
  let X := fun (a : κ) (x : κ × n × n → ℂ) => Matrix.of fun i k => x (a, i, k)
  have hX : ∀ a, IsPolynomialMatrix (X a) :=
    fun a i k => IsComplexPolynomial.coord (a, i, k)
  let F := fun (p : κ × κ × n × n) (x : κ × n × n → ℂ) =>
    (X p.1 x * X p.2.1 x - X p.2.1 x * X p.1 x) p.2.2.1 p.2.2.2
  have hF : ∀ p, IsComplexPolynomial (F p) :=
    fun ⟨a, b, i, k⟩ => ((hX a).mul (hX b) |>.sub ((hX b).mul (hX a))) i k
  let t := fun j (p : κ × n × n) => T j p.1 p.2.1 p.2.2
  obtain ⟨φ, hφ, y, hy, he, hr⟩ := lift_complex_system_real hρ F hF t
    (fun ⟨a, i, k⟩ => ht a i k) (fun ⟨a, b, i, k⟩ => hc a b i k)
    {p | p.1 ∈ S} (fun ⟨a, i, k⟩ ha => hs a ha i k)
  refine ⟨φ, hφ, fun j a => X a (y j), fun a i k => hy (a, i, k),
    fun j a b => ?_, fun j a ha i k => hr j (a, i, k) ha⟩
  exact Matrix.ext fun i k => sub_eq_zero.mp (he j (a, b, i, k))

/-- The same correction with real input and output matrices. All generators
are constrained to be real before projecting to real entries. -/
theorem lift_commuting_real (hρ : IsScale ρ) (T : ℕ → κ → Matrix n n ℝ)
    (ht : ∀ a i k, Moderate ρ (fun j => ‖T j a i k‖))
    (hc : ∀ a b i k, Small ρ (fun j => ‖(T j a * T j b - T j b * T j a) i k‖)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (V : ℕ → κ → Matrix n n ℝ),
      (∀ a i k, Small (ρ ∘ φ) (fun j => ‖V j a i k - T (φ j) a i k‖)) ∧
      ∀ j a b, Commute (V j a) (V j b) := by
  let t := fun j a => (T j a).map Complex.ofRealHom
  have coe (r : ℝ) : Complex.ofRealHom r = (r : ℂ) := rfl
  have ht' : ∀ a i k, Moderate ρ (fun j => ‖t j a i k‖) := fun a i k => by
    simpa [t] using ht a i k
  have hc' : ∀ a b i k, Small ρ (fun j => ‖(t j a * t j b - t j b * t j a) i k‖) := by
    intro a b i k
    simp only [t, ← Matrix.map_mul, Matrix.sub_apply, Matrix.map_apply,
      coe, ← Complex.ofReal_sub, Complex.norm_real]
    exact hc a b i k
  obtain ⟨φ, hφ, U, hu, hcomm, hr⟩ := lift_commuting hρ t ht' hc' Set.univ
    (fun a _ i k => by simpa [t] using small_zero hρ)
  let V := fun j a => (U j a).map Complex.re
  have hV (j : ℕ) (a : κ) : (V j a).map Complex.ofRealHom = U j a :=
    Matrix.ext fun i k => Complex.ext rfl (hr j a (Set.mem_univ _) i k).symm
  refine ⟨φ, hφ, V, fun a i k => ?_, fun j a b => ?_⟩
  · have h := hu a i k
    simp only [← hV, t, Matrix.map_apply, coe, ← Complex.ofReal_sub,
      Complex.norm_real] at h
    exact h
  · change V j a * V j b = V j b * V j a
    apply Matrix.map_injective (f := ⇑Complex.ofRealHom) Complex.ofReal_injective
    simp only [Matrix.map_mul, hV]
    exact (hcomm j a b).eq

end SimApprox
end
end

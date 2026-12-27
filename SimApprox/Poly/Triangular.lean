module

public import SimApprox.Poly.MatrixSystem
public import SimApprox.Poly.Stability
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Correcting triangular data for fixed diagonal classes

Treat all entries of the generators and the complex change of basis as
variables of one finite polynomial system. Only the generators selected
by the reality condition are required to have real entries.
-/

@[expose] public section
noncomputable section
namespace SimApprox

open scoped Matrix

variable {κ n γ : Type*} [Finite κ] [Fintype n] [LinearOrder n] {ρ : ℕ → ℝ}

/-- Given approximate triangular data and fixed class labels, correct the
generators and basis simultaneously. Equal labels prescribe equal diagonal
entries of every transformed generator. Every power lower bound on a diagonal
difference persists, and the basis stays complex. -/
theorem lift_triangular_system (hρ : IsScale ρ) (T : ℕ → κ → Matrix n n ℂ)
    (Q : ℕ → Matrix n n ℂ) (g : n → γ) (S : Set κ)
    (ht : ∀ a i k, Moderate ρ (fun j => ‖T j a i k‖))
    (hq : ∀ i k, Moderate ρ (fun j => ‖Q j i k‖))
    (hc : ∀ a b i k, Small ρ (fun j => ‖(T j a * T j b - T j b * T j a) i k‖))
    (hu : ∀ i k, Small ρ (fun j => ‖((Q j)ᴴ * Q j - 1) i k‖))
    (hl : ∀ a i k, k < i → Small ρ (fun j => ‖((Q j)ᴴ * T j a * Q j) i k‖))
    (hd : ∀ a i k, g i = g k → Small ρ (fun j =>
      ‖((Q j)ᴴ * T j a * Q j) i i - ((Q j)ᴴ * T j a * Q j) k k‖))
    (hs : ∀ a ∈ S, ∀ i k, Small ρ (fun j => (T j a i k).im)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (U : ℕ → κ → Matrix n n ℂ) (V : ℕ → Matrix n n ℂ),
      (∀ a i k, Small (ρ ∘ φ) (fun j => ‖U j a i k - T (φ j) a i k‖)) ∧
      (∀ i k, Small (ρ ∘ φ) (fun j => ‖V j i k - Q (φ j) i k‖)) ∧
      (∀ j a b, Commute (U j a) (U j b)) ∧
      (∀ j, V j ∈ Matrix.unitaryGroup n ℂ) ∧
      (∀ j a, ((V j)ᴴ * U j a * V j).BlockTriangular id) ∧
      (∀ j a i k, g i = g k →
        ((V j)ᴴ * U j a * V j) i i = ((V j)ᴴ * U j a * V j) k k) ∧
      (∀ j a, a ∈ S → ∀ i k, (U j a i k).im = 0) ∧
      ∀ a i k, Apart ρ (fun j =>
        ‖((Q j)ᴴ * T j a * Q j) i i - ((Q j)ᴴ * T j a * Q j) k k‖) →
        Apart (ρ ∘ φ) (fun j =>
          ‖((V j)ᴴ * U j a * V j) i i - ((V j)ᴴ * U j a * V j) k k‖) := by
  let σ := Option κ × n × n
  let X := fun (a : Option κ) (x : σ → ℂ) => Matrix.of fun i k => x (a, i, k)
  let D := fun (a : κ) (x : σ → ℂ) => (X none x)ᴴ * X (some a) x * X none x
  have hX : ∀ a, IsPolynomialMatrix (X a) :=
    fun a i k => IsComplexPolynomial.coord (a, i, k)
  have hD : ∀ a, IsPolynomialMatrix (D a) :=
    fun a => ((hX none).conjTranspose.mul (hX (some a))).mul (hX none)
  -- Each summand indexes one family of scalar equations.
  let I := (κ × κ × n × n) ⊕ (n × n) ⊕ (κ × {p : n × n // p.2 < p.1}) ⊕
    (κ × {p : n × n // g p.1 = g p.2})
  let F : I → (σ → ℂ) → ℂ
    | .inl (a, b, i, k), x =>
      (X (some a) x * X (some b) x - X (some b) x * X (some a) x) i k
    | .inr (.inl (i, k)), x => ((X none x)ᴴ * X none x - 1) i k
    | .inr (.inr (.inl (a, p))), x => D a x p.val.1 p.val.2
    | .inr (.inr (.inr (a, p))), x => D a x p.val.1 p.val.1 - D a x p.val.2 p.val.2
  have hF : ∀ p, IsComplexPolynomial (F p) := by
    rintro (⟨a, b, i, k⟩ | ⟨i, k⟩ | ⟨a, ⟨⟨i, k⟩, h⟩⟩ | ⟨a, ⟨⟨i, k⟩, h⟩⟩)
    · exact ((hX (some a)).mul (hX (some b)) |>.sub ((hX (some b)).mul (hX (some a)))) i k
    · exact ((hX none).conjTranspose.mul (hX none) |>.sub (IsPolynomialMatrix.const 1)) i k
    · exact hD a i k
    · exact (hD a i i).sub (hD a k k)
  let t : ℕ → σ → ℂ
    | j, (none, i, k) => Q j i k
    | j, (some a, i, k) => T j a i k
  have hm : ∀ p, Moderate ρ (fun j => ‖t j p‖) := by
    rintro ⟨_ | a, i, k⟩
    · exact hq i k
    · exact ht a i k
  have he : ∀ p, Small ρ (fun j => ‖F p (t j)‖) := by
    rintro (⟨a, b, i, k⟩ | ⟨i, k⟩ | ⟨a, ⟨⟨i, k⟩, h⟩⟩ | ⟨a, ⟨⟨i, k⟩, h⟩⟩)
    · exact hc a b i k
    · exact hu i k
    · exact hl a i k h
    · exact hd a i k h
  let R : Set σ := {p | Option.elim p.1 False (fun a => a ∈ S)}
  have hr : ∀ p ∈ R, Small ρ (fun j => (t j p).im) := by
    rintro ⟨_ | a, i, k⟩ h
    · exact (h : False).elim
    · exact hs a h i k
  obtain ⟨φ, hφ, y, hy, hyF, hyR⟩ := lift_complex_system_real hρ F hF t hm he R hr
  refine ⟨φ, hφ, fun j a => X (some a) (y j), fun j => X none (y j),
    fun a i k => hy (some a, i, k), fun i k => hy (none, i, k), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun j a b => Matrix.ext fun i k => sub_eq_zero.mp (hyF j (.inl (a, b, i, k)))
  · exact fun j => Matrix.mem_unitaryGroup_iff'.mpr
      (Matrix.ext fun i k => sub_eq_zero.mp (hyF j (.inr (.inl (i, k)))))
  · exact fun j a i k h => hyF j (.inr (.inr (.inl (a, ⟨(i, k), h⟩))))
  · exact fun j a i k h => sub_eq_zero.mp (hyF j (.inr (.inr (.inr (a, ⟨(i, k), h⟩)))))
  · exact fun j a h i k => hyR j (some a, i, k) h
  · intro a i k ha
    have ht' : ∀ p, Moderate (ρ ∘ φ) (fun j => ‖(t ∘ φ) j p‖) :=
      fun p => (hm p).subseq hφ
    have hdiff : ∀ p, Small (ρ ∘ φ) (fun j => ‖(t ∘ φ) j p - y j p‖) := fun p => by
      simpa only [norm_sub_rev (y _ _), Function.comp_apply] using hy p
    have h := ((hD a i i).sub (hD a k k)).small_sub (hρ.subseq hφ) ht' hdiff
    apply (ha.subseq hφ).perturb _ (hρ.subseq hφ)
    apply h.mono
    refine Filter.Eventually.of_forall fun j => ?_
    rw [abs_norm]
    exact abs_norm_sub_norm_le _ _

omit [LinearOrder n] in
/-- On a common subsequence choose one representative per class of
negligibly close tuples. Distinct classes are separated by a power in
at least one fixed coordinate. Empty coordinate sets are allowed. -/
theorem diagonal_classes (hρ : IsScale ρ) (d : ℕ → κ → n → ℂ) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (g : n → n),
      (∀ i, g (g i) = g i) ∧
      (∀ a i k, g i = g k → Small (ρ ∘ φ) (fun j => ‖d (φ j) a i - d (φ j) a k‖)) ∧
      ∀ i k, g i ≠ g k → ∃ a, Apart (ρ ∘ φ) (fun j => ‖d (φ j) a i - d (φ j) a k‖) := by
  let f := fun (p : κ × n × n) j => ‖d j p.1 p.2.1 - d j p.1 p.2.2‖
  obtain ⟨φ, hφ, hd⟩ := finite_scale_dichotomy ρ f
  let R := fun i k => ∀ a, Small (ρ ∘ φ) (fun j => ‖d (φ j) a i - d (φ j) a k‖)
  have hr : Equivalence R := by
    constructor
    · intro i a
      simpa using small_zero (hρ.subseq hφ)
    · intro i k h a
      simpa only [norm_sub_rev (d _ _ i)] using h a
    · intro i k l h h' a
      apply ((h a).add (h' a) (hρ.subseq hφ)).mono
      refine Filter.Eventually.of_forall fun j => ?_
      rw [abs_norm]
      apply le_trans _ (le_abs_self _)
      simpa only [sub_add_sub_cancel] using
        norm_add_le (d (φ j) a i - d (φ j) a k) (d (φ j) a k - d (φ j) a l)
  let s : Setoid n := ⟨R, hr⟩
  let g := fun i => (Quotient.mk s i).out
  have hg (i k : n) : g i = g k ↔ R i k :=
    Quotient.out_injective.eq_iff.trans (Quotient.eq (r := s))
  refine ⟨φ, hφ, g, fun i => (hg _ _).mpr (Quotient.mk_out (s := s) i),
    fun a i k h => (hg _ _).mp h a, ?_⟩
  intro i k hik
  obtain ⟨a, ha⟩ := not_forall.mp (mt (hg i k).mpr hik)
  exact ⟨a, (hd (a, i, k)).resolve_left ha⟩

/-- Choose the diagonal classes and merge their characters. The input
includes the approximate triangularizing basis. Both the basis and the
generators may be corrected on the resulting subsequence. -/
theorem lift_diagonal_classes (hρ : IsScale ρ) (T : ℕ → κ → Matrix n n ℂ)
    (Q : ℕ → Matrix n n ℂ) (S : Set κ)
    (ht : ∀ a i k, Moderate ρ (fun j => ‖T j a i k‖))
    (hq : ∀ i k, Moderate ρ (fun j => ‖Q j i k‖))
    (hc : ∀ a b i k, Small ρ (fun j => ‖(T j a * T j b - T j b * T j a) i k‖))
    (hu : ∀ i k, Small ρ (fun j => ‖((Q j)ᴴ * Q j - 1) i k‖))
    (hl : ∀ a i k, k < i → Small ρ (fun j => ‖((Q j)ᴴ * T j a * Q j) i k‖))
    (hs : ∀ a ∈ S, ∀ i k, Small ρ (fun j => (T j a i k).im)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (U : ℕ → κ → Matrix n n ℂ) (V : ℕ → Matrix n n ℂ)
      (g : n → n), (∀ i, g (g i) = g i) ∧
      (∀ a i k, Small (ρ ∘ φ) (fun j => ‖U j a i k - T (φ j) a i k‖)) ∧
      (∀ i k, Small (ρ ∘ φ) (fun j => ‖V j i k - Q (φ j) i k‖)) ∧
      (∀ j a b, Commute (U j a) (U j b)) ∧
      (∀ j, V j ∈ Matrix.unitaryGroup n ℂ) ∧
      (∀ j a, ((V j)ᴴ * U j a * V j).BlockTriangular id) ∧
      (∀ j a, a ∈ S → ∀ i k, (U j a i k).im = 0) ∧
      (∀ j a i k, g i = g k →
        ((V j)ᴴ * U j a * V j) i i = ((V j)ᴴ * U j a * V j) k k) ∧
      ∀ i k, g i ≠ g k → ∃ a, Apart (ρ ∘ φ) (fun j =>
        ‖((V j)ᴴ * U j a * V j) i i - ((V j)ᴴ * U j a * V j) k k‖) := by
  obtain ⟨φ, hφ, g, hg, hd, ha⟩ :=
    diagonal_classes hρ (fun j a i => ((Q j)ᴴ * T j a * Q j) i i)
  obtain ⟨ψ, hψ, U, V, hU, hV, hcomm, hunit, htri, heq, hr, hsep⟩ :=
    lift_triangular_system (hρ.subseq hφ) (T ∘ φ) (Q ∘ φ) g S
      (fun a i k => (ht a i k).subseq hφ) (fun i k => (hq i k).subseq hφ)
      (fun a b i k => (hc a b i k).subseq hφ) (fun i k => (hu i k).subseq hφ)
      (fun a i k h => (hl a i k h).subseq hφ) hd (fun a h i k => (hs a h i k).subseq hφ)
  refine ⟨φ ∘ ψ, hφ.comp hψ, U, V, g, hg, hU, hV, hcomm, hunit, htri, hr, heq, ?_⟩
  intro i k h
  obtain ⟨a, h⟩ := ha i k h
  exact ⟨a, hsep a i k h⟩

end SimApprox
end
end

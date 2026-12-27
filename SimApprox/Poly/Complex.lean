module

public import SimApprox.Poly.Lift

/-! # Fixed equations involving complex conjugation

Separate the real and imaginary parts of both variables and equations.
The two real polynomial witnesses must work on the entire coordinate space.
-/

@[expose] public section
noncomputable section
namespace SimApprox

open MvPolynomial

variable {σ : Type*}

/-- Real coordinates of a complex tuple. -/
def complexCoords (x : σ → ℂ) : σ ⊕ σ → ℝ :=
  Sum.elim (fun i => (x i).re) (fun i => (x i).im)

/-- A complex-valued function whose real and imaginary parts are real polynomials.
Such a function may involve conjugation. -/
def IsComplexPolynomial (F : (σ → ℂ) → ℂ) : Prop :=
  ∃ p q : MvPolynomial (σ ⊕ σ) ℝ, ∀ x,
    eval (complexCoords x) p = (F x).re ∧ eval (complexCoords x) q = (F x).im

namespace IsComplexPolynomial

variable {F G : (σ → ℂ) → ℂ}

theorem coord (i : σ) : IsComplexPolynomial (fun x => x i) :=
  ⟨X (.inl i), X (.inr i), fun _ => ⟨eval_X _, eval_X _⟩⟩

theorem const (a : ℂ) : IsComplexPolynomial (σ := σ) (fun _ => a) :=
  ⟨C a.re, C a.im, fun _ => ⟨eval_C _, eval_C _⟩⟩

theorem add (hF : IsComplexPolynomial F) (hG : IsComplexPolynomial G) :
    IsComplexPolynomial (fun x => F x + G x) := by
  obtain ⟨p, q, hp⟩ := hF
  obtain ⟨r, s, hr⟩ := hG
  exact ⟨p + r, q + s, fun x => by simp [(hp x).1, (hp x).2, (hr x).1, (hr x).2]⟩

theorem sub (hF : IsComplexPolynomial F) (hG : IsComplexPolynomial G) :
    IsComplexPolynomial (fun x => F x - G x) := by
  obtain ⟨p, q, hp⟩ := hF
  obtain ⟨r, s, hr⟩ := hG
  exact ⟨p - r, q - s, fun x => by simp [(hp x).1, (hp x).2, (hr x).1, (hr x).2]⟩

theorem mul (hF : IsComplexPolynomial F) (hG : IsComplexPolynomial G) :
    IsComplexPolynomial (fun x => F x * G x) := by
  obtain ⟨p, q, hp⟩ := hF
  obtain ⟨r, s, hr⟩ := hG
  exact ⟨p * r - q * s, p * s + q * r,
    fun x => by simp [(hp x).1, (hp x).2, (hr x).1, (hr x).2]⟩

theorem pow (hF : IsComplexPolynomial F) (n : ℕ) :
    IsComplexPolynomial (fun x => F x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using const (σ := σ) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hF

theorem conj (hF : IsComplexPolynomial F) :
    IsComplexPolynomial (fun x => starRingEnd ℂ (F x)) := by
  obtain ⟨p, q, hp⟩ := hF
  exact ⟨p, -q, fun x => by simp [(hp x).1, (hp x).2]⟩

theorem re (hF : IsComplexPolynomial F) :
    IsComplexPolynomial (fun x => ((F x).re : ℂ)) := by
  obtain ⟨p, q, hp⟩ := hF
  exact ⟨p, 0, fun x => by simp [(hp x).1]⟩

theorem im (hF : IsComplexPolynomial F) :
    IsComplexPolynomial (fun x => ((F x).im : ℂ)) := by
  obtain ⟨p, q, hp⟩ := hF
  exact ⟨q, 0, fun x => by simp [(hp x).2]⟩

variable {τ : Type*} {f : τ → (σ → ℂ) → ℂ}

theorem sum (s : Finset τ) (hf : ∀ i ∈ s, IsComplexPolynomial (f i)) :
    IsComplexPolynomial (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (σ := σ) 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem prod (s : Finset τ) (hf : ∀ i ∈ s, IsComplexPolynomial (f i)) :
    IsComplexPolynomial (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const (σ := σ) 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem mv_eval (P : MvPolynomial σ ℂ) : IsComplexPolynomial (fun x => eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using const (σ := σ) a
  | add P Q hp hq => simpa only [_root_.map_add] using hp.add hq
  | mul_X P i hp => simpa only [_root_.map_mul, eval_X] using hp.mul (coord i)

end IsComplexPolynomial

variable {ρ : ℕ → ℝ} {ι : Type*} [Finite σ] [Finite ι]

private theorem small_complex_norm {a : ℕ → ℂ} (hρ : IsScale ρ)
    (hr : Small ρ (fun j => (a j).re)) (hi : Small ρ (fun j => (a j).im)) :
    Small ρ (fun j => ‖a j‖) := by
  have hr' : Small ρ (fun j => |(a j).re|) := by simpa only [Small, abs_abs] using hr
  have hi' : Small ρ (fun j => |(a j).im|) := by simpa only [Small, abs_abs] using hi
  apply (hr'.add hi' hρ).mono
  exact Filter.Eventually.of_forall fun j => by
    rw [abs_norm]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (le_abs_self _)

/-- Lift a finite system of complex equations involving real and imaginary
parts and conjugation. Both real systems are solved on the same subsequence. -/
theorem lift_complex_system (hρ : IsScale ρ) (F : ι → (σ → ℂ) → ℂ)
    (hpoly : ∀ i, IsComplexPolynomial (F i)) (x : ℕ → σ → ℂ)
    (hx : ∀ i, Moderate ρ (fun j => ‖x j i‖))
    (hF : ∀ i, Small ρ (fun j => ‖F i (x j)‖)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (y : ℕ → σ → ℂ),
      (∀ i, Small (ρ ∘ φ) (fun j => ‖y j i - x (φ j) i‖)) ∧
      ∀ j i, F i (y j) = 0 := by
  unfold IsComplexPolynomial at hpoly
  choose p q he using hpoly
  let u := fun j => complexCoords (x j)
  let G := Sum.elim p q
  have hu : ∀ i, Moderate ρ (fun j => u j i) := by
    rintro (i | i)
    · exact (hx i).mono hρ (Filter.Eventually.of_forall fun j => by
        rw [abs_norm]; exact Complex.abs_re_le_norm _)
    · exact (hx i).mono hρ (Filter.Eventually.of_forall fun j => by
        rw [abs_norm]; exact Complex.abs_im_le_norm _)
  have hG : ∀ i, Small ρ (fun j => eval (u j) (G i)) := by
    rintro (i | i)
    · exact (hF i).mono (Filter.Eventually.of_forall fun j => by
        change |eval (complexCoords (x j)) (p i)| ≤ _
        rw [(he i _).1, abs_norm]
        exact Complex.abs_re_le_norm _)
    · exact (hF i).mono (Filter.Eventually.of_forall fun j => by
        change |eval (complexCoords (x j)) (q i)| ≤ _
        rw [(he i _).2, abs_norm]
        exact Complex.abs_im_le_norm _)
  obtain ⟨φ, hφ, v, hv, hv'⟩ := lift_finite_system hρ G u hu hG
  let y := fun j i => Complex.mk (v j (.inl i)) (v j (.inr i))
  have hy (j : ℕ) : complexCoords (y j) = v j := by
    funext i
    cases i <;> rfl
  refine ⟨φ, hφ, y, fun i => ?_, fun j i => ?_⟩
  · exact small_complex_norm (a := fun j => y j i - x (φ j) i)
      (hρ.subseq hφ) (hv (.inl i)) (hv (.inr i))
  · apply Complex.ext
    · rw [← (he i _).1, hy]
      exact hv' j (.inl i)
    · rw [← (he i _).2, hy]
      exact hv' j (.inr i)

/-- Enforce exact reality on any prescribed subset of the complex coordinates
by adjoining the imaginary parts to the residuals. -/
theorem lift_complex_system_real (hρ : IsScale ρ) (F : ι → (σ → ℂ) → ℂ)
    (hpoly : ∀ i, IsComplexPolynomial (F i)) (x : ℕ → σ → ℂ)
    (hx : ∀ i, Moderate ρ (fun j => ‖x j i‖))
    (hF : ∀ i, Small ρ (fun j => ‖F i (x j)‖))
    (S : Set σ) (hS : ∀ i ∈ S, Small ρ (fun j => (x j i).im)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (y : ℕ → σ → ℂ),
      (∀ i, Small (ρ ∘ φ) (fun j => ‖y j i - x (φ j) i‖)) ∧
      (∀ j i, F i (y j) = 0) ∧ ∀ j i, i ∈ S → (y j i).im = 0 := by
  let G : ι ⊕ S → (σ → ℂ) → ℂ := Sum.elim F (fun i z => ((z i).im : ℂ))
  have hp : ∀ i, IsComplexPolynomial (G i) := by
    rintro (i | i)
    · exact hpoly i
    · exact (IsComplexPolynomial.coord (σ := σ) i).im
  have hg : ∀ i, Small ρ (fun j => ‖G i (x j)‖) := by
    rintro (i | i)
    · exact hF i
    · simpa [Small, G] using hS i i.property
  obtain ⟨φ, hφ, y, hy, he⟩ := lift_complex_system hρ G hp x hx hg
  refine ⟨φ, hφ, y, hy, fun j i => he j (.inl i), fun j i hi => ?_⟩
  simpa [G] using he j (.inr ⟨i, hi⟩)

end SimApprox
end
end

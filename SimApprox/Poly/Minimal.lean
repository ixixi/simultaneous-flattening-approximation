module

public import SimApprox.Scale.Bounds
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.EraseLead

/-! # Minimal degree in the last variable

The coefficient ring is fixed. Each evaluation of its elements is a ring
homomorphism to the reals. Minimality ranges over every fixed polynomial
and every strictly increasing subsequence, including further extractions.
-/

@[expose] public section
namespace SimApprox

open Polynomial Filter

variable {A : Type*} [CommRing A] {ρ z : ℕ → ℝ} {f : ℕ → A →+* ℝ}

/-- An attainable degree somewhere along the sequence. -/
private def AttainableDegree (ρ : ℕ → ℝ) (f : ℕ → A →+* ℝ) (z : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (P : A[X]), P.natDegree = n ∧
    Small (ρ ∘ φ) (fun j => P.eval₂ (f (φ j)) (z (φ j))) ∧
    Apart (ρ ∘ φ) (fun j => f (φ j) P.leadingCoeff)

private theorem AttainableDegree.subseq {φ : ℕ → ℕ} (hφ : StrictMono φ) {n : ℕ}
    (h : AttainableDegree (ρ ∘ φ) (f ∘ φ) (z ∘ φ) n) : AttainableDegree ρ f z n := by
  obtain ⟨ψ, hψ, P, hP, hs, ha⟩ := h
  exact ⟨φ ∘ ψ, hφ.comp hψ, P, hP, hs, ha⟩

/-- Repeatedly erase negligible leading terms. Support size decreases even
when the polynomial being erased is constant. -/
private theorem small_coeff_of_unattainable (hρ : IsScale ρ) (hz : Moderate ρ z)
    (P : A[X]) (hs : Small ρ (fun j => P.eval₂ (f j) (z j)))
    (hmin : ∀ n ≤ P.natDegree, ¬ AttainableDegree ρ f z n) :
    ∀ k : ℕ, Small ρ (fun j => f j (P.coeff k)) := by
  induction hn : P.support.card using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases hp : P = 0
    · intro k
      simpa [hp] using small_zero hρ
    have ha : Small ρ (fun j => f j P.leadingCoeff) := by
      by_contra h
      obtain ⟨φ, hφ, hbound⟩ := apart_subseq_of_not_small h
      exact hmin _ le_rfl ⟨φ, hφ, P, rfl, hs.subseq hφ, hbound⟩
    have hs' : Small ρ (fun j => P.eraseLead.eval₂ (f j) (z j)) := by
      simp only [← self_sub_C_mul_X_pow, eval₂_sub, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
      exact hs.sub (ha.mul_moderate (hz.pow hρ _) hρ) hρ
    intro k
    by_cases hk : k = P.natDegree
    · rw [hk, coeff_natDegree]
      exact ha
    have hlt : P.eraseLead.support.card < n := hn ▸ eraseLead_support_card_lt hp
    have hd : P.eraseLead.natDegree ≤ P.natDegree :=
      P.eraseLead_natDegree_le.trans (Nat.sub_le _ _)
    simp only [← eraseLead_coeff_of_ne (f := P) k hk]
    exact ih _ hlt P.eraseLead hs' (fun d hd' => hmin _ (hd'.trans hd)) rfl k

private theorem apart_derivative_of_minimal (hρ : IsScale ρ) (hz : Moderate ρ z)
    {P : A[X]} (hP : 0 < P.natDegree) (ha : Apart ρ (fun j => f j P.leadingCoeff))
    (hmin : ∀ n < P.natDegree, ¬ AttainableDegree ρ f z n) :
    Apart ρ (fun j => P.derivative.eval₂ (f j) (z j)) := by
  by_contra hd
  obtain ⟨φ, hφ, hs⟩ := small_subseq_of_not_apart hρ hd
  have hh := small_coeff_of_unattainable (f := f ∘ φ) (hρ.subseq hφ) (hz.subseq hφ)
    P.derivative hs (fun n hn h => hmin n (hn.trans_lt (natDegree_derivative_lt hP.ne'))
      (h.subseq hφ)) (P.natDegree - 1)
  -- The coefficient in degree t-1 specializes to t times the leading coefficient.
  have he (j : ℕ) :
      f j (P.derivative.coeff (P.natDegree - 1)) = f j P.leadingCoeff * P.natDegree := by
    rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hP, coeff_natDegree,
      _root_.map_mul, map_natCast]
  simp only [Function.comp_apply, he] at hh
  apply (ha.subseq hφ).not_small (hρ.subseq hφ)
  apply hh.mono
  refine Eventually.of_forall fun j => ?_
  rw [abs_mul, Nat.abs_cast]
  exact le_mul_of_one_le_right (abs_nonneg _) (Nat.one_le_cast.mpr hP)

/-- The two cases of the last-variable induction in Lemma 3.1. In the
second case the derivative already has an eventual power lower bound on
the chosen subsequence, and all lower-degree relations descend to coefficients. -/
theorem minimal_polynomial_dichotomy (hρ : IsScale ρ) (hz : Moderate ρ z) (f : ℕ → A →+* ℝ) :
    (∀ R : A[X], Small ρ (fun j => R.eval₂ (f j) (z j)) →
      ∀ k : ℕ, Small ρ (fun j => f j (R.coeff k))) ∨
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (P : A[X]), 0 < P.natDegree ∧
      Small (ρ ∘ φ) (fun j => P.eval₂ (f (φ j)) (z (φ j))) ∧
      Apart (ρ ∘ φ) (fun j => f (φ j) P.leadingCoeff) ∧
      Apart (ρ ∘ φ) (fun j => P.derivative.eval₂ (f (φ j)) (z (φ j))) ∧
      ∀ R : A[X], R.natDegree < P.natDegree →
        Small (ρ ∘ φ) (fun j => R.eval₂ (f (φ j)) (z (φ j))) →
        ∀ k : ℕ, Small (ρ ∘ φ) (fun j => f (φ j) (R.coeff k)) := by
  classical
  by_cases hex : ∃ n, AttainableDegree ρ f z n
  · obtain ⟨φ, hφ, P, he, hs, ha⟩ := Nat.find_spec hex
    have hp : 0 < P.natDegree := by
      apply Nat.pos_of_ne_zero
      intro h0
      have hc : P = C P.leadingCoeff := by
        rw [leadingCoeff, h0, ← eq_C_of_natDegree_eq_zero h0]
      apply ha.not_small (hρ.subseq hφ)
      simpa only [show ∀ j, P.eval₂ (f j) (z j) = f j P.leadingCoeff from
        fun j => (congrArg (Polynomial.eval₂ (f j) (z j)) hc).trans (eval₂_C _ _)] using hs
    have hmin : ∀ n < P.natDegree, ¬ AttainableDegree (ρ ∘ φ) (f ∘ φ) (z ∘ φ) n :=
      fun n hn h => Nat.find_min hex (hn.trans_eq he) (h.subseq hφ)
    refine Or.inr ⟨φ, hφ, P, hp, hs, ha,
      apart_derivative_of_minimal (hρ.subseq hφ) (hz.subseq hφ) hp ha hmin, ?_⟩
    exact fun R hR h => small_coeff_of_unattainable (f := f ∘ φ) (hρ.subseq hφ)
      (hz.subseq hφ) R h (fun n hn => hmin _ (hn.trans_lt hR))
  · exact Or.inl fun R hs =>
      small_coeff_of_unattainable hρ hz R hs (fun n _ h => hex ⟨n, h⟩)

end SimApprox
end

module

public import Mathlib.Algebra.Polynomial.CancelLeads
import Mathlib.Tactic.Ring

/-! # Pseudo-division for lifting fixed polynomial systems

All identities are over the original coefficient ring. In the lifting argument
this ring consists of polynomials in the coordinates already treated by induction.
-/

@[expose] public section

namespace SimApprox

open Polynomial

variable {A : Type*} [CommRing A]

/-- Pseudo-division with a prescribed exponent. The remainder can vanish, even
when the divisor has degree zero. No regularity of its leading coefficient is needed. -/
theorem pseudo_div_of_lt (P F : A[X]) (b : ℕ) (h : F.natDegree < P.natDegree + b) :
    ∃ Q R : A[X], C P.leadingCoeff ^ b * F = Q * P + R ∧
      (R = 0 ∨ R.natDegree < P.natDegree) := by
  induction b generalizing F with
  | zero =>
    exact ⟨0, F, by simp, Or.inr (by simpa using h)⟩
  | succ b ih =>
    by_cases hP : P.natDegree = 0
    · have he : C P.leadingCoeff = P := by
        rw [leadingCoeff, hP, ← eq_C_of_natDegree_eq_zero hP]
      exact ⟨C P.leadingCoeff ^ b * F, 0, by rw [he]; ring, Or.inl rfl⟩
    rcases lt_or_ge F.natDegree P.natDegree with hF | hF
    · refine ⟨0, C P.leadingCoeff ^ (b + 1) * F, by simp, Or.inr ?_⟩
      rw [← _root_.map_pow]
      exact (natDegree_C_mul_le _ _).trans_lt hF
    have hdrop := natDegree_cancelLeads_lt_of_natDegree_le_natDegree hF
      ((Nat.pos_of_ne_zero hP).trans_le hF)
    obtain ⟨Q, R, hid, hr⟩ := ih (P.cancelLeads F) (by omega)
    rw [cancelLeads, Nat.sub_eq_zero_of_le hF, pow_zero, mul_one] at hid
    refine ⟨Q + C P.leadingCoeff ^ b * (C F.leadingCoeff * X ^ (F.natDegree - P.natDegree)),
      R, ?_, hr⟩
    rw [add_mul, add_right_comm (Q * P), ← hid]
    ring

/-- The fixed pseudo-division identity for each requested polynomial in Lemma 3.1. -/
theorem pseudo_div (P F : A[X]) :
    ∃ b : ℕ, ∃ Q R : A[X], C P.leadingCoeff ^ b * F = Q * P + R ∧
      (R = 0 ∨ R.natDegree < P.natDegree) :=
  ⟨F.natDegree + 1 - P.natDegree, pseudo_div_of_lt P F _ (by omega)⟩

/-- Choose all the fixed identities at once. A positive divisor degree lets us
use the same finite coefficient range for every remainder, including zero. -/
theorem pseudo_div_family {ι : Type*} {P : A[X]} (hP : 0 < P.natDegree) (F : ι → A[X]) :
    ∃ (b : ι → ℕ) (Q R : ι → A[X]), ∀ i,
      C P.leadingCoeff ^ b i * F i = Q i * P + R i ∧ (R i).natDegree < P.natDegree := by
  choose b Q R h using fun i => pseudo_div P (F i)
  refine ⟨b, Q, R, fun i => ⟨(h i).1, ?_⟩⟩
  rcases (h i).2 with h0 | hlt
  · simpa [h0] using hP
  · exact hlt

variable {B : Type*} [CommRing B] {P F Q R : A[X]} {b : ℕ}

/-- Evaluate the pseudo-remainder as a difference of two multiples. -/
theorem pseudo_div_eval (h : C P.leadingCoeff ^ b * F = Q * P + R) (f : A →+* B) (z : B) :
    R.eval₂ f z = f P.leadingCoeff ^ b * F.eval₂ f z - Q.eval₂ f z * P.eval₂ f z := by
  have he := congrArg (Polynomial.eval₂ f z) h
  rw [eval₂_mul, eval₂_pow, eval₂_C, eval₂_add, eval₂_mul] at he
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he.symm)

/-- Vanishing of a finite family of specialized coefficients kills the whole
polynomial, uniformly in the final coordinate. -/
theorem eval₂_zero_of_coeff {n : ℕ} (f : A →+* B) (z : B)
    (hr : R = 0 ∨ R.natDegree < n) (hc : ∀ k : Fin n, f (R.coeff k) = 0) :
    R.eval₂ f z = 0 := by
  rcases hr with rfl | hlt
  · exact eval₂_zero _ _
  · rw [eval₂_eq_sum_range' f hlt]
    exact Finset.sum_eq_zero fun i hi => by rw [hc ⟨i, Finset.mem_range.mp hi⟩, zero_mul]

/-- After correcting the coefficients of the remainder and the last coordinate,
the original equation holds. Cancellation only takes place in the target ring. -/
theorem pseudo_div_elim [NoZeroDivisors B] (f : A →+* B) (z : B)
    (h : C P.leadingCoeff ^ b * F = Q * P + R) (hr : R = 0 ∨ R.natDegree < P.natDegree)
    (ha : f P.leadingCoeff ≠ 0) (hp : P.eval₂ f z = 0)
    (hc : ∀ k : Fin P.natDegree, f (R.coeff k) = 0) : F.eval₂ f z = 0 := by
  have he := pseudo_div_eval h f z
  rw [eval₂_zero_of_coeff f z hr hc, hp, mul_zero, sub_zero] at he
  exact (mul_eq_zero_iff_left (pow_ne_zero b ha)).mp he.symm

end SimApprox

end

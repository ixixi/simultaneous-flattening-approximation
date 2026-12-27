module

public import SimApprox.Scale.Bounds
public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic.Ring

/-! # Evaluation of fixed polynomials along a moderate sequence -/

@[expose] public section
namespace SimApprox

open Polynomial

variable {ρ z w : ℕ → ℝ} {A : Type*} [CommRing A] {f g : ℕ → A →+* ℝ}

/-- A negligible perturbation preserves a polynomial upper bound. -/
theorem moderate_of_small_sub (hρ : IsScale ρ) (hz : Moderate ρ z)
    (hd : Small ρ (fun j => z j - w j)) : Moderate ρ w := by
  simpa only [sub_sub_cancel] using hz.sub hd.moderate hρ

private theorem small_add_sub_add {a b c d : ℕ → ℝ} (hρ : IsScale ρ)
    (hac : Small ρ (fun j => a j - c j)) (hbd : Small ρ (fun j => b j - d j)) :
    Small ρ (fun j => (a j + b j) - (c j + d j)) := by
  simpa only [add_sub_add_comm] using hac.add hbd hρ

private theorem small_mul_sub_mul {a b c d : ℕ → ℝ} (hρ : IsScale ρ)
    (ha : Moderate ρ a) (hd : Moderate ρ d)
    (hac : Small ρ (fun j => a j - c j)) (hbd : Small ρ (fun j => b j - d j)) :
    Small ρ (fun j => a j * b j - c j * d j) := by
  convert (hac.mul_moderate hd hρ).add (hbd.mul_moderate ha hρ) hρ using 1
  funext j
  ring

theorem moderate_eval₂ (hρ : IsScale ρ) (hf : ∀ a, Moderate ρ (fun j => f j a))
    (hz : Moderate ρ z) (P : A[X]) : Moderate ρ (fun j => P.eval₂ (f j) (z j)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa only [eval₂_add] using hp.add hq hρ
  | monomial n a => simpa only [eval₂_monomial] using (hf a).mul (hz.pow hρ n) hρ

theorem small_eval₂_sub (hρ : IsScale ρ) (hf : ∀ a, Moderate ρ (fun j => f j a))
    (hz : Moderate ρ z) (hfg : ∀ a, Small ρ (fun j => f j a - g j a))
    (hzw : Small ρ (fun j => z j - w j)) (P : A[X]) :
    Small ρ (fun j => P.eval₂ (f j) (z j) - P.eval₂ (g j) (w j)) := by
  induction P using Polynomial.induction_on with
  | C a => simpa only [eval₂_C] using hfg a
  | add P Q hp hq =>
    simpa only [eval₂_add] using small_add_sub_add hρ hp hq
  | monomial n a ih =>
    simp only [pow_succ, ← mul_assoc, eval₂_mul_X]
    exact small_mul_sub_mul hρ (moderate_eval₂ hρ hf hz (C a * X ^ n))
      (moderate_of_small_sub hρ hz hzw) ih hzw

variable {σ : Type*} {x y : ℕ → σ → ℝ}

theorem moderate_mv_eval (hρ : IsScale ρ) (hx : ∀ i, Moderate ρ (fun j => x j i))
    (P : MvPolynomial σ ℝ) : Moderate ρ (fun j => MvPolynomial.eval (x j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using moderate_const hρ a
  | add P Q hp hq => simpa only [_root_.map_add] using hp.add hq hρ
  | mul_X P i hp =>
    simpa only [_root_.map_mul, MvPolynomial.eval_X] using hp.mul (hx i) hρ

theorem small_mv_eval_sub (hρ : IsScale ρ) (hx : ∀ i, Moderate ρ (fun j => x j i))
    (hxy : ∀ i, Small ρ (fun j => x j i - y j i)) (P : MvPolynomial σ ℝ) :
    Small ρ (fun j => MvPolynomial.eval (x j) P - MvPolynomial.eval (y j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C, sub_self] using small_zero hρ
  | add P Q hp hq =>
    simpa only [_root_.map_add] using small_add_sub_add hρ hp hq
  | mul_X P i hp =>
    simp only [_root_.map_mul, MvPolynomial.eval_X]
    exact small_mul_sub_mul hρ (moderate_mv_eval hρ hx P)
      (moderate_of_small_sub hρ (hx i) (hxy i)) hp (hxy i)

/-- Split the first coordinate off as a univariate polynomial variable. -/
theorem eval_fin_cons {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℝ)
    (u : Fin m → ℝ) (t : ℝ) :
    MvPolynomial.eval (Fin.cons t u) P =
      (MvPolynomial.finSuccEquiv ℝ m P).eval₂ (MvPolynomial.eval u) t := by
  rw [MvPolynomial.eval_eq_eval_mv_eval', eval₂_eq_eval_map]

end SimApprox
end

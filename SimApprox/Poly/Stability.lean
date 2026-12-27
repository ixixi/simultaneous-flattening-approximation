module

public import SimApprox.Poly.Complex

/-! # Stability of fixed complex expressions along a moderate sequence -/

@[expose] public section
namespace SimApprox
open Filter MvPolynomial

variable {σ : Type*} {ρ : ℕ → ℝ} {x y : ℕ → σ → ℂ} {F : (σ → ℂ) → ℂ}

theorem moderate_complexCoords (hρ : IsScale ρ) (hx : ∀ i, Moderate ρ (fun j => ‖x j i‖)) :
    ∀ i, Moderate ρ (fun j => complexCoords (x j) i) := by
  rintro (i | i)
  · apply (hx i).mono hρ
    exact Eventually.of_forall fun j => by rw [abs_norm]; exact Complex.abs_re_le_norm _
  · apply (hx i).mono hρ
    exact Eventually.of_forall fun j => by rw [abs_norm]; exact Complex.abs_im_le_norm _

theorem small_complexCoords_sub (hxy : ∀ i, Small ρ (fun j => ‖x j i - y j i‖)) :
    ∀ i, Small ρ (fun j => complexCoords (x j) i - complexCoords (y j) i) := by
  rintro (i | i)
  · apply (hxy i).mono
    exact Eventually.of_forall fun j => by
      rw [abs_norm]; exact Complex.abs_re_le_norm (x j i - y j i)
  · apply (hxy i).mono
    exact Eventually.of_forall fun j => by
      rw [abs_norm]; exact Complex.abs_im_le_norm (x j i - y j i)

theorem IsComplexPolynomial.moderate (hF : IsComplexPolynomial F) (hρ : IsScale ρ)
    (hx : ∀ i, Moderate ρ (fun j => ‖x j i‖)) : Moderate ρ (fun j => ‖F (x j)‖) := by
  obtain ⟨p,q,h⟩ := hF
  have hm := moderate_mv_eval (x := fun j => complexCoords (x j)) hρ (moderate_complexCoords hρ hx)
  have hp : Moderate ρ (fun j => |eval (complexCoords (x j)) p|) := by
    simpa only [Moderate, abs_abs] using hm p
  have hq : Moderate ρ (fun j => |eval (complexCoords (x j)) q|) := by
    simpa only [Moderate, abs_abs] using hm q
  apply (hp.add hq hρ).mono hρ
  refine Eventually.of_forall fun j => ?_
  rw [abs_norm, (h _).1, (h _).2]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (le_abs_self _)

theorem IsComplexPolynomial.small_sub (hF : IsComplexPolynomial F) (hρ : IsScale ρ)
    (hx : ∀ i, Moderate ρ (fun j => ‖x j i‖))
    (hxy : ∀ i, Small ρ (fun j => ‖x j i - y j i‖)) :
    Small ρ (fun j => ‖F (x j) - F (y j)‖) := by
  obtain ⟨p,q,h⟩ := hF
  have hs := small_mv_eval_sub (x := fun j => complexCoords (x j))
    (y := fun j => complexCoords (y j)) hρ (moderate_complexCoords hρ hx)
    (small_complexCoords_sub hxy)
  have hp : Small ρ (fun j => |eval (complexCoords (x j)) p - eval (complexCoords (y j)) p|) := by
    simpa only [Small, abs_abs] using hs p
  have hq : Small ρ (fun j => |eval (complexCoords (x j)) q - eval (complexCoords (y j)) q|) := by
    simpa only [Small, abs_abs] using hs q
  apply (hp.add hq hρ).mono
  refine Eventually.of_forall fun j => ?_
  rw [abs_norm, (h _).1, (h _).1, (h _).2, (h _).2]
  exact (Complex.norm_le_abs_re_add_abs_im (F (x j) - F (y j))).trans (le_abs_self _)

end SimApprox
end

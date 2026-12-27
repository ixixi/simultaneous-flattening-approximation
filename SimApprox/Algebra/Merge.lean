module

public import SimApprox.Poly.Triangular
public import SimApprox.Algebra.Triangularize
public import SimApprox.Singular.Cap

/-! # Merging diagonal classes after correcting the commutators -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Filter

variable {r : ℕ} {ρ : ℕ → ℝ} {κ : Type} [Fintype κ]

theorem unitary_entry_le {Q : Matrix (Fin r) (Fin r) ℂ}
    (h : Qᴴ * Q = 1) (i k : Fin r) : ‖Q i k‖ ≤ 1 := by
  have hu : Qᴴ * (Qᴴ)ᴴ = diagonal (fun _ => ((1 : ℝ) : ℂ)) := by
    rw [Matrix.conjTranspose_conjTranspose,h]
    simp
  have he := diagonal_row_energy Qᴴ hu k
  simp only [Matrix.conjTranspose_apply,norm_star] at he
  have hh := Finset.single_le_sum (f := fun a => ‖Q a k‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [he] at hh
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact hh

theorem moderate_near {x y : ℕ → ℂ} (hρ : IsScale ρ)
    (hx : Moderate ρ (fun j => ‖x j‖)) (hy : Small ρ (fun j => ‖y j - x j‖)) :
    Moderate ρ (fun j => ‖y j‖) := by
  apply (hy.moderate.add hx hρ).mono hρ
  filter_upwards with j
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (norm_le_norm_sub_add (y j) (x j)).trans (le_abs_self _)

theorem small_near_trans {x y z : ℕ → ℂ} (hρ : IsScale ρ)
    (h₁ : Small ρ (fun j => ‖x j - y j‖)) (h₂ : Small ρ (fun j => ‖y j - z j‖)) :
    Small ρ (fun j => ‖x j - z j‖) := by
  apply (h₁.add h₂ hρ).mono
  filter_upwards with j
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (y j) _).trans (le_abs_self _)

/-- Start with approximate commutators in the original coordinates.
The two corrections preserve all required real entries. -/
theorem merge_characters
    (hρ : IsScale ρ) (T : ℕ → κ → Matrix (Fin r) (Fin r) ℂ) (S : Set κ)
    (ht : ∀ a i k, Moderate ρ (fun j => ‖T j a i k‖))
    (hc : ∀ a b i k, Small ρ (fun j => ‖(T j a * T j b - T j b * T j a) i k‖))
    (hs : ∀ a ∈ S, ∀ i k, Small ρ (fun j => (T j a i k).im)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (U : ℕ → κ → Matrix (Fin r) (Fin r) ℂ)
      (V : ℕ → Matrix (Fin r) (Fin r) ℂ) (g : Fin r → Fin r),
      (∀ i, g (g i) = g i) ∧
      (∀ a i k, Small (ρ ∘ φ) (fun j => ‖U j a i k - T (φ j) a i k‖)) ∧
      (∀ a i k, Moderate (ρ ∘ φ) (fun j => ‖U j a i k‖)) ∧
      (∀ j a b, Commute (U j a) (U j b)) ∧
      (∀ j, V j ∈ Matrix.unitaryGroup (Fin r) ℂ) ∧
      (∀ j a, ((V j)ᴴ * U j a * V j).BlockTriangular id) ∧
      (∀ j a, a ∈ S → ∀ i k, (U j a i k).im = 0) ∧
      (∀ j a i k, g i = g k →
        ((V j)ᴴ * U j a * V j) i i = ((V j)ᴴ * U j a * V j) k k) ∧
      ∀ i k, g i ≠ g k → ∃ a, Apart (ρ ∘ φ) (fun j =>
        ‖((V j)ᴴ * U j a * V j) i i - ((V j)ᴴ * U j a * V j) k k‖) := by
  obtain ⟨φ,hφ,W,hw,hcomm,hreal⟩ := lift_commuting hρ T ht hc S hs
  choose Q hQ hl using fun j => simultaneous_triangularization (W j) (hcomm j)
  have hq := hρ.subseq hφ
  have hm (a i k) : Moderate (ρ ∘ φ) (fun j => ‖W j a i k‖) :=
    moderate_near (x := fun j => T (φ j) a i k) hq ((ht a i k).subseq hφ) (hw a i k)
  have hmQ (i k) : Moderate (ρ ∘ φ) (fun j => ‖Q j i k‖) := by
    apply (moderate_const hq 1).mono hq
    filter_upwards with j
    rw [abs_of_nonneg (norm_nonneg _),abs_one]
    exact unitary_entry_le (hQ j) _ _
  obtain ⟨ψ,hψ,U,V,g,hg,hU,_,hc',hu,htr,hr,he,hsep⟩ :=
    lift_diagonal_classes hq W Q S hm hmQ
      (fun a b i k => by simp only [show ∀ j, W j a * W j b = W j b * W j a from
        fun j => (hcomm j a b).eq, sub_self, Matrix.zero_apply, norm_zero]; exact small_zero hq)
      (fun i k => by simp only [hQ,sub_self,Matrix.zero_apply,norm_zero]; exact small_zero hq)
      (fun a i k h => by simp only [show ∀ j, ((Q j)ᴴ * W j a * Q j) i k = 0 from
        fun j => hl j a h,norm_zero]; exact small_zero hq)
      (fun a ha i k => by simp only [fun j => hreal j a ha i k]; exact small_zero hq)
  refine ⟨φ ∘ ψ,hφ.comp hψ,U,V,g,hg,?_,?_,hc',hu,htr,hr,he,hsep⟩
  · exact fun a i k => small_near_trans (y := fun j => W (ψ j) a i k)
      (hq.subseq hψ) (hU a i k) ((hw a i k).subseq hψ)
  exact fun a i k => moderate_near (x := fun j => W (ψ j) a i k)
    (hq.subseq hψ) ((hm a i k).subseq hψ) (hU a i k)

end SimApprox
end
end

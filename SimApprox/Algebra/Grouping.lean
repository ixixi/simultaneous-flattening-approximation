module

public import SimApprox.Algebra.Moderate
public import SimApprox.Algebra.Merge

/-! # From diagonal classes to a fixed family of primary projections -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Filter

variable {r : ℕ} {ρ : ℕ → ℝ} {κ : Type}

theorem moderate_mat_mul (hρ : IsScale ρ) (X Y : ℕ → Matrix (Fin r) (Fin r) ℂ)
    (hx : ∀ i k, Moderate ρ (fun j => ‖X j i k‖))
    (hy : ∀ i k, Moderate ρ (fun j => ‖Y j i k‖)) :
    ∀ i k, Moderate ρ (fun j => ‖(X j * Y j) i k‖) := by
  let V : ℕ → Bool → Matrix (Fin r) (Fin r) ℂ := fun j b => if b then X j else Y j
  have hv (b : Bool) (i k) : Moderate ρ (fun j => ‖V j b i k‖) := by
    cases b
    · exact hy i k
    · exact hx i k
  simpa [V] using moderate_matrix_list_prod hρ V hv [true,false]

theorem moderate_unitary (hρ : IsScale ρ) (Q : ℕ → Matrix (Fin r) (Fin r) ℂ)
    (hu : ∀ j, Q j ∈ Matrix.unitaryGroup (Fin r) ℂ) :
    (∀ i k, Moderate ρ (fun j => ‖Q j i k‖)) ∧
    (∀ i k, Moderate ρ (fun j => ‖(Q j)ᴴ i k‖)) := by
  have h (i k) : Moderate ρ (fun j => ‖Q j i k‖) := by
    apply (moderate_const hρ 1).mono hρ
    filter_upwards with j
    rw [abs_of_nonneg (norm_nonneg _),abs_one]
    exact unitary_entry_le (Matrix.mem_unitaryGroup_iff'.mp (hu j)) _ _
  exact ⟨h,fun i k => by simpa only [Matrix.conjTranspose_apply,norm_star] using h k i⟩

theorem commute_in_unitary_basis {A B Q : Matrix (Fin r) (Fin r) ℂ}
    (hu : Q ∈ Matrix.unitaryGroup (Fin r) ℂ) (hc : Commute A B) :
    Commute (Qᴴ * A * Q) (Qᴴ * B * Q) := by
  have hh : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hu
  have he (C D : Matrix (Fin r) (Fin r) ℂ) :
      Qᴴ * C * Q * (Qᴴ * D * Q) = Qᴴ * (C * D) * Q := by
    rw [Matrix.mul_assoc _ Q, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q Qᴴ,
      hh,Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  exact (he A B).trans ((congrArg (fun Z => Qᴴ * Z * Q) hc.eq).trans (he B A).symm)

/-- Each fixed point is the representative of its diagonal class. -/
abbrev PrimaryIndex (g : Fin r → Fin r) := {i : Fin r // g i = i}

def primaryGroup (g : Fin r → Fin r) (hg : ∀ i, g (g i) = g i) (i : Fin r) : PrimaryIndex g :=
  ⟨g i,hg i⟩

theorem primaryGroup_surjective (g : Fin r → Fin r) (hg : ∀ i, g (g i) = g i) :
    Function.Surjective (primaryGroup g hg) :=
  fun i => ⟨i.val, Subtype.ext i.property⟩


/-- All sizes and representatives are fixed before constructing the matrices. -/
theorem grouped_primary (hρ : IsScale ρ) (hr : 0 < r)
    (T : ℕ → κ → Matrix (Fin r) (Fin r) ℂ)
    (Q : ℕ → Matrix (Fin r) (Fin r) ℂ)
    (g : Fin r → Fin r) (hg : ∀ i, g (g i) = g i)
    (ht : ∀ a i k, Moderate ρ (fun j => ‖T j a i k‖))
    (hc : ∀ j a b, Commute (T j a) (T j b))
    (hu : ∀ j, Q j ∈ Matrix.unitaryGroup (Fin r) ℂ)
    (htr : ∀ j a, ((Q j)ᴴ * T j a * Q j).BlockTriangular id)
    (he : ∀ j a i k, g i = g k →
      ((Q j)ᴴ * T j a * Q j) i i = ((Q j)ᴴ * T j a * Q j) k k)
    (hs : ∀ i k, g i ≠ g k → ∃ a, Apart ρ (fun j =>
      ‖((Q j)ᴴ * T j a * Q j) i i - ((Q j)ᴴ * T j a * Q j) k k‖)) :
    ∃ (lam : ℕ → PrimaryIndex g → κ → ℂ)
      (P : ℕ → PrimaryIndex g → Matrix (Fin r) (Fin r) ℂ),
      (∀ h a, Moderate ρ (fun j => ‖lam j h a‖)) ∧
      (∀ h k, h ≠ k → ∃ a, Apart ρ (fun j => ‖lam j h a - lam j k a‖)) ∧
      (∀ h i k, Moderate ρ (fun j => ‖P j h i k‖)) ∧
      ∀ᶠ j in atTop, Function.Injective (lam j) ∧
        IsPrimarySystem (primaryGroup g hg) (fun a => (Q j)ᴴ * T j a * Q j) (lam j) (P j) := by
  let V := fun (j : ℕ) a => (Q j)ᴴ * T j a * Q j
  let lam := fun j (h : PrimaryIndex g) a => V j a h.val h.val
  obtain ⟨hq,hqa⟩ := moderate_unitary hρ Q hu
  have hv (a i k) : Moderate ρ (fun j => ‖V j a i k‖) :=
    moderate_mat_mul hρ (fun j => (Q j)ᴴ * T j a) Q
      (moderate_mat_mul hρ _ (fun j => T j a) hqa (ht a)) hq i k
  have hl (h a) : Moderate ρ (fun j => ‖lam j h a‖) := hv a h.val h.val
  have ha (h k : PrimaryIndex g) (hh : h ≠ k) :
      ∃ a, Apart ρ (fun j => ‖lam j h a - lam j k a‖) :=
    hs h.val k.val (by rw [h.property,k.property]; exact mt Subtype.ext hh)
  obtain ⟨P,hp,h⟩ := moderate_primary_components hρ hr _ (primaryGroup_surjective g hg)
    V lam hv hl ha htr (fun j a i => he j a i (g i) (hg i).symm)
    (fun j a b => commute_in_unitary_basis (hu j) (hc j a b))
  exact ⟨lam,P,hl,ha,hp,h⟩

end SimApprox
end
end

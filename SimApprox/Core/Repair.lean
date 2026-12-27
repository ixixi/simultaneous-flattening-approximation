module

public import SimApprox.Core.Minors
public import SimApprox.Poly.MatrixSystem
public import SimApprox.Poly.Stability

/-! # Repairing a finite family of rank constraints together

The low-rank comparison matrices may depend on both the index and the term
of the sequence. They do not enter the variables or coefficients of the
polynomial system. All the output matrices use the same corrected tuple.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Filter

variable {ρ : ℕ → ℝ}

/-- Negligible entry errors from a matrix of rank at most n imply negligible
minors of order n+1. The index types are fixed. -/
theorem small_minor_of_approx {I J : Type*} [Finite I] [Finite J] {n : ℕ}
    (hρ : IsScale ρ) (A B : ℕ → Matrix I J ℂ)
    (ha : ∀ r c, Moderate ρ (fun j => ‖A j r c‖))
    (hb : ∀ j, (B j).rank ≤ n)
    (he : ∀ r c, Small ρ (fun j => ‖A j r c - B j r c‖))
    (p : Fin (n+1) → I) (q : Fin (n+1) → J) :
    Small ρ (fun j => ‖((A j).submatrix p q).det‖) := by
  let M (x : I × J → ℂ) := Matrix.of fun r c => x (r,c)
  have hm : IsPolynomialMatrix M := fun r c => IsComplexPolynomial.coord (r,c)
  let a := fun j (i : I × J) => A j i.1 i.2
  let b := fun j (i : I × J) => B j i.1 i.2
  have h := (hm.minor p q).small_sub (x := a) (y := b) hρ
    (fun i => ha i.1 i.2) (fun i => he i.1 i.2)
  have hz (j : ℕ) : ((M (b j)).submatrix p q).det = 0 :=
    (rank_le_iff_minors (B j) n).mp (hb j) p q
  simp only [hz, sub_zero] at h
  exact h

/-- Correct a fixed tuple subject to auxiliary polynomial equations, rank
bounds with different matrix shapes, and prescribed real coordinates. -/
theorem repair_rank_system {σ τ ι : Type*} [Finite σ] [Finite τ] [Finite ι]
    {I J : ι → Type*} [∀ i, Finite (I i)] [∀ i, Finite (J i)]
    (hρ : IsScale ρ) (n : ℕ) (F : τ → (σ → ℂ) → ℂ) (hF : ∀ t, IsComplexPolynomial (F t))
    (A : (i : ι) → (σ → ℂ) → Matrix (I i) (J i) ℂ) (hA : ∀ i, IsPolynomialMatrix (A i))
    (x : ℕ → σ → ℂ) (hx : ∀ s, Moderate ρ (fun j => ‖x j s‖))
    (hres : ∀ t, Small ρ (fun j => ‖F t (x j)‖))
    (hnear : ∀ i, ∃ B : ℕ → Matrix (I i) (J i) ℂ, (∀ j, (B j).rank ≤ n) ∧
      ∀ r c, Small ρ (fun j => ‖A i (x j) r c - B j r c‖))
    (S : Set σ) (hS : ∀ s ∈ S, Small ρ (fun j => (x j s).im)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (y : ℕ → σ → ℂ),
      (∀ s, Small (ρ ∘ φ) (fun j => ‖y j s - x (φ j) s‖)) ∧
      (∀ j t, F t (y j) = 0) ∧ (∀ j i, (A i (y j)).rank ≤ n) ∧
      ∀ j s, s ∈ S → (y j s).im = 0 := by
  let D := Σ i, (Fin (n+1) → I i) × (Fin (n+1) → J i)
  let G : τ ⊕ D → (σ → ℂ) → ℂ := Sum.elim F fun k z =>
    ((A k.1 z).submatrix k.2.1 k.2.2).det
  have hg : ∀ t, IsComplexPolynomial (G t) := by
    rintro (t | ⟨i,p,q⟩)
    · exact hF t
    · exact (hA i).minor p q
  have hsmall : ∀ t, Small ρ (fun j => ‖G t (x j)‖) := by
    rintro (t | ⟨i,p,q⟩)
    · exact hres t
    · obtain ⟨B,hb,he⟩ := hnear i
      exact small_minor_of_approx hρ (fun j => A i (x j)) B
        (fun r c => (hA i r c).moderate hρ hx) hb he p q
  obtain ⟨φ,hφ,y,hy,he,hr⟩ := lift_complex_system_real hρ G hg x hx hsmall S hS
  exact ⟨φ,hφ,y,hy,fun j t => he j (.inl t),
    fun j i => (rank_le_iff_minors _ _).mpr fun p q => he j (.inr ⟨i,p,q⟩), hr⟩

end SimApprox
end
end

module

public import SimApprox.Basic

/-! # Finite polynomial tests for rank

One can index minors by arbitrary maps from a fixed finite set. Repetitions
are harmless and the tests are vacuous when one side is empty.
-/

@[expose] public section
namespace SimApprox

variable {F : Type*} [Field F] {I J : Type*} [Finite I] [Finite J]

/-- Restricting to a suitable set of k rows retains rank k. -/
theorem select_rows (A : Matrix I J F) {k : ℕ} (h : k ≤ A.rank) :
    ∃ r : Fin k → I, (A.submatrix r id).rank = k := by
  obtain ⟨κ, a, ha, he, hi⟩ := exists_linearIndependent' F A.row
  let : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  have hi' : LinearIndependent F (A.submatrix a id).row := hi
  have hc : Fintype.card κ = A.rank := by
    rw [← hi'.rank_matrix, ← Matrix.finrank_span_range_row]
    exact (congrArg (fun W : Submodule F (J → F) => Module.finrank F W) he).trans A.finrank_span_range_row
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := κ)
    (by rw [Fintype.card_fin, hc]; exact h)
  have hb : LinearIndependent F (A.submatrix (a ∘ b) id).row := hi.comp b b.injective
  exact ⟨a ∘ b, hb.rank_matrix.trans (Fintype.card_fin k)⟩

theorem exists_nonsingular_minor (A : Matrix I J F) {k : ℕ} (h : k ≤ A.rank) :
    ∃ (r : Fin k → I) (c : Fin k → J), (A.submatrix r c).det ≠ 0 := by
  obtain ⟨r, hr⟩ := select_rows A h
  obtain ⟨c, hc⟩ := select_rows (A.submatrix r id).transpose
    (k := k) (by rw [Matrix.rank_transpose, hr])
  have he : (A.submatrix r c).rank = Fintype.card (Fin k) := by
    rw [← Matrix.rank_transpose, Fintype.card_fin]
    exact hc
  exact ⟨r, c, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr he))).ne_zero⟩

/-- The equations used in exact repair, valid also when the cap exceeds a side. -/
theorem rank_le_iff_minors (A : Matrix I J F) (n : ℕ) :
    A.rank ≤ n ↔ ∀ (r : Fin (n+1) → I) (c : Fin (n+1) → J), (A.submatrix r c).det = 0 := by
  constructor
  · intro h r c
    by_contra hm
    have hs := (A.rank_submatrix_le r c).trans h
    rw [Matrix.rank_of_det_ne_zero hm, Fintype.card_fin] at hs
    exact Nat.not_succ_le_self _ hs
  · intro h
    by_contra! hlt
    obtain ⟨r, c, hm⟩ := exists_nonsingular_minor (k := n+1) A hlt
    exact hm (h r c)

end SimApprox
end

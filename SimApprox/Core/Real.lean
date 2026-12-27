module

public import SimApprox.Core.Kernel

/-! # Real descent for the bounded rank conditions

A complex polynomial correction may have auxiliary nonreal coordinates.
Only the generators and the two boundary matrices need to be real for the
word matrices to descend. -/

@[expose] public section
noncomputable section
namespace SimApprox

variable {α E P I J : Type} {r : ℕ}

/-- A field extension preserves and reflects the rank of a finite matrix. -/
theorem rank_field_map [Finite I] [Finite J] {F G : Type*} [Field F] [Field G]
    (f : F →+* G) (A : Matrix I J F) : (A.map f).rank = A.rank := by
  have h (n : ℕ) : (A.map f).rank ≤ n ↔ A.rank ≤ n := by
    rw [rank_le_iff_minors, rank_le_iff_minors]
    simp only [← f.map_det_submatrix, map_eq_zero]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem wordEval_field_map {F G : Type} [Field F] [Field G] (f : F →+* G)
    (T : α → Matrix (Fin r) (Fin r) F) {s : ℕ} (w : Word α s) :
    (wordEval T w).map f = wordEval (fun a => (T a).map f) w := by
  unfold wordEval
  rw [← RingHom.mapMatrix_apply, map_list_prod, List.map_map]
  rfl

theorem wordKernel_field_map {F G : Type} [Field F] [Field G] (f : F →+* G)
    (T : α → Matrix (Fin r) (Fin r) F) (C : Matrix E (Fin r) F)
    (L : Matrix P (Fin r) F) (e : I → J → E) (p : I → J → P) :
    (wordKernel T C L e p).map f =
      wordKernel (fun a => (T a).map f) (C.map f) (L.map f) e p := by
  ext u v
  simp only [wordKernel, Matrix.map_apply, Matrix.of_apply, ← wordEval_field_map,
    ← Matrix.map_mul, Matrix.mulVec, dotProduct, map_sum, map_mul,
    Matrix.map_apply]

theorem ofReal_matrix_re {A : Matrix I J ℂ} (h : ∀ i j, (A i j).im = 0) :
    (A.map Complex.re).map Complex.ofRealHom = A := by
  ext i j
  exact Complex.ext rfl (h i j).symm

/-- Extract real data after the simultaneous complex repair. -/
theorem real_wordKernel_rank [Finite α] [Finite I] [Finite J]
    (T : α → Matrix (Fin r) (Fin r) ℂ) (C : Matrix E (Fin r) ℂ)
    (L : Matrix P (Fin r) ℂ) (e : I → J → E) (p : I → J → P)
    (hT : ∀ a i j, (T a i j).im = 0) (hC : ∀ i j, (C i j).im = 0)
    (hL : ∀ i j, (L i j).im = 0) :
    (wordKernel (fun a => (T a).map Complex.re) (C.map Complex.re)
      (L.map Complex.re) e p).rank = (wordKernel T C L e p).rank := by
  rw [← rank_field_map Complex.ofRealHom, wordKernel_field_map,
    ofReal_matrix_re hC, ofReal_matrix_re hL]
  have ht : (fun a => ((T a).map Complex.re).map Complex.ofRealHom) = T :=
    funext fun a => ofReal_matrix_re (hT a)
  rw [ht]

theorem real_commute {T U : Matrix (Fin r) (Fin r) ℂ}
    (hT : ∀ i j, (T i j).im = 0) (hU : ∀ i j, (U i j).im = 0) (hc : Commute T U) :
    Commute (T.map Complex.re) (U.map Complex.re) := by
  change T.map Complex.re * U.map Complex.re = U.map Complex.re * T.map Complex.re
  have h : (T.map Complex.re * U.map Complex.re).map Complex.ofRealHom =
      (U.map Complex.re * T.map Complex.re).map Complex.ofRealHom := by
    rw [Matrix.map_mul, Matrix.map_mul, ofReal_matrix_re hT, ofReal_matrix_re hU, hc.eq]
  ext i j
  exact Complex.ofReal_injective (congrArg (fun M => M i j) h)

end SimApprox
end
end

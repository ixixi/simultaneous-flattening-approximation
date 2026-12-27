module

public import SimApprox.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Iterating the small-side estimate

This file isolates the arithmetic of Proposition 2.2. The geometric
one-step estimate is an explicit hypothesis. Its constant is chosen
before the ambient dimension, and so is the resulting exponent.
-/

@[expose] public section
noncomputable section
namespace SimApprox

/-- Removing one of the smallest balanced blocks shrinks the cut
by a fixed fraction, even when its size is not a multiple of q. -/
theorem remove_block_bound {s q : ℕ} (hq : 0 < q) (hs : q ≤ s) :
    (1 + 1 / (2 * (q : ℝ))) * ((s - s / q : ℕ) : ℝ) ≤ s := by
  have hdiv := Nat.div_pos hs hq
  have hrem := (Nat.mod_lt s hq).le.trans (Nat.le_mul_of_pos_right q hdiv)
  have h : s ≤ 2 * q * (s / q) := by
    rw [mul_assoc, two_mul]
    exact (Nat.div_add_mod s q).symm.le.trans (Nat.add_le_add_left hrem _)
  have h' : ((s - s / q : ℕ) : ℝ) ≤ 2 * (q : ℝ) * (s / q : ℕ) := by
    exact_mod_cast (Nat.sub_le s (s / q)).trans h
  rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
  have hq' : 0 < 2 * (q : ℝ) := by positivity
  have hfrac := (div_le_iff₀ hq').mpr (h'.trans_eq (mul_comm _ _))
  apply (add_le_add_right hfrac _).trans
  rw [Nat.cast_sub (Nat.div_le_self _ _), sub_add_cancel]

/-- A linear error loss at each balanced step leads to only a polynomial
loss over all cuts. This applies to errors and to squared errors alike. -/
theorem small_side_recurrence (k : ℕ) (hk : 0 < k) (C : ℝ) (hC : 0 ≤ C) :
    ∃ p : ℕ, ∀ {d : ℕ} (_hd : 1 ≤ d) (E : Finset (Fin d) → ℝ) (ε : ℝ), 0 ≤ ε →
      (∀ S, S.card ≤ k → E S ≤ ε) →
      (∀ S, k < S.card → ∃ T, T.card ≤ S.card - S.card / (k + 1) ∧ E S ≤ C * E T) →
      ∀ S, E S ≤ (d : ℝ) ^ p * ε := by
  let q := k + 1
  let a : ℝ := 1 + 1 / (2 * (q : ℝ))
  have hq : 1 < q := Nat.succ_lt_succ hk
  have ha : 1 < a := lt_add_of_pos_right _ (by positivity)
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt C ha
  refine ⟨p, ?_⟩
  intro d hd E ε hε hbase hstep S
  suffices ∀ s : ℕ, 1 ≤ s → ∀ U, U.card ≤ s → E U ≤ (s : ℝ) ^ p * ε from
    this d hd S ((Finset.card_le_univ S).trans_eq (Fintype.card_fin d))
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs U hU
    rcases le_or_gt U.card k with h | h
    · exact (hbase U h).trans (le_mul_of_one_le_left hε (one_le_pow₀ (Nat.one_le_cast.mpr hs)))
    obtain ⟨T,hT,he⟩ := hstep U h
    let b := U.card - U.card / q
    have hb : 0 < b := Nat.sub_pos_of_lt (Nat.div_lt_self (hk.trans h) hq)
    have hlt : b < s := (Nat.sub_lt (hk.trans h) (Nat.div_pos h (by omega))).trans_le hU
    have hab : a * (b : ℝ) ≤ s :=
      (remove_block_bound (q := q) (by omega) h).trans (Nat.cast_le.mpr hU)
    refine he.trans ((mul_le_mul_of_nonneg_left (ih b hlt hb T hT) hC).trans ?_)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hε
    refine (mul_le_mul_of_nonneg_right hp.le (pow_nonneg (Nat.cast_nonneg b) p)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans ha.le) (Nat.cast_nonneg _)) hab p

end SimApprox
end
end

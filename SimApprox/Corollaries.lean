module

public import SimApprox.Cut.Partition
public import SimApprox.Endpoints

/-! # From a single block estimate to local tests

The block estimate used in this file is proved in Cut.SmallCuts. It is
for the original, uncompressed array. The interpolation step uses the
full field claim at the specified rank. Neither is assumed globally.
-/

@[expose] public section
noncomputable section
namespace SimApprox

variable {F : Type} [NormedField F] {d n : ℕ} {m : Fin d → ℕ}

/-- A witness for just one cut, measured in squared Frobenius error. -/
def CutBudget (n : ℕ) (X : Arr F m) (S : Finset (Fin d)) (η : ℝ) : Prop :=
  ∃ Z : Arr F m, (flat S Z).rank ≤ n ∧ sqF (X - Z) ≤ η

/-- The geometric step needed before iterating Proposition 2.2.
Only the block cuts and their relative complements are used. -/
def BlockEstimate (n : ℕ) (X : Arr F m) (C : ℝ) : Prop :=
  ∀ S : Finset (Fin d), n < S.card →
    ∀ B : Fin (n+1) → Finset (Fin d), Finset.univ.biUnion B = S →
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) → (∀ i, 0 < (B i).card) →
      ∀ η : ℝ, 0 ≤ η →
      (∀ i, CutBudget n X (B i) η ∧ CutBudget n X (S \ B i) η) →
      CutBudget n X S (C * η)

theorem CutBudget.mono {X : Arr F m} {S : Finset (Fin d)} {η θ : ℝ}
    (h : CutBudget n X S η) (he : η ≤ θ) : CutBudget n X S θ := by
  obtain ⟨Z,hZ,hη⟩ := h
  exact ⟨Z,hZ,hη.trans he⟩

/-- The exponent is fixed before the field, number of axes and all their dimensions.
The induction uses witnesses, so there is no need to take infima. -/
theorem iterate_block_estimate (n : ℕ) (hn : 1 ≤ n) (C : ℝ) :
    ∃ p : ℕ, ∀ {F : Type} [NormedField F] {d : ℕ}, 1 ≤ d →
      ∀ {m : Fin d → ℕ} (X : Arr F m), BlockEstimate n X C →
      ∀ η : ℝ, 0 ≤ η → (∀ S, S.card ≤ n → CutBudget n X S η) →
        Cutwise n X ((d : ℝ)^p * η) := by
  let a : ℝ := 1 + 1 / (2 * ((n+1 : ℕ) : ℝ))
  have ha : 1 < a := lt_add_of_pos_right _ (by positivity)
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt C ha
  refine ⟨p,?_⟩
  intro F inst d hd m X step η hη base
  suffices h : ∀ s : ℕ, 1 ≤ s → ∀ S : Finset (Fin d), S.card ≤ s →
      CutBudget n X S ((s : ℝ)^p * η) from
    fun S => h d hd S ((Finset.card_le_univ S).trans_eq (Fintype.card_fin d))
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs S hS
    rcases le_or_gt S.card n with h|h
    · exact (base S h).mono (le_mul_of_one_le_left hη (one_le_pow₀ (Nat.one_le_cast.mpr hs)))
    obtain ⟨B,hB,hdis,hsize⟩ := small_side_partition S (n+1) (by omega) h
    let b := S.card - S.card / (n+1)
    have hb : 0 < b := Nat.sub_pos_of_lt (Nat.div_lt_self (by omega) (by omega))
    have hlt : b < s := (Nat.sub_lt (by omega) (Nat.div_pos h (by omega))).trans_le hS
    have hab : a * (b : ℝ) ≤ s :=
      (remove_block_bound (q := n+1) (by omega) h).trans (Nat.cast_le.mpr hS)
    apply (step S h B hB hdis (fun i => (hsize i).2.1) ((b : ℝ)^p * η)
      (by positivity) fun i => ⟨ih b hlt hb _ (hsize i).2.2.2.1,
        ih b hlt hb _ (hsize i).2.2.2.2⟩).mono
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hη
    apply (mul_le_mul_of_nonneg_right hp.le (pow_nonneg (Nat.cast_nonneg b) p)).trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans ha.le) (Nat.cast_nonneg _)) hab p

/-- Integer-power interpolation used in Corollary 8.1. The common tensor
can be replaced by zero if its squared error exceeds one. -/
theorem FieldClaim.local_of_cutwise {N p : ℕ} {K η : ℝ} (hc : FieldClaim F n N K)
    (hd : 2 ≤ d) (hm : ∀ i, 0 < m i) {X : Arr F m} (hX : sqF X = 1)
    (hη : 0 ≤ η) (h : Cutwise n X ((d : ℝ)^p * η)) :
    ∃ Y : Arr F m, AllCuts n Y ∧ sqF (X - Y) ^ (N+p) ≤ K * (d : ℝ) ^ (N+p) * η := by
  obtain ⟨Y,hY,he⟩ := hc d hd m hm X hX _ (by positivity) h
  rw [← mul_assoc,mul_assoc K,← pow_add] at he
  rcases le_or_gt (sqF (X-Y)) 1 with hle | hgt
  · refine ⟨Y,hY,?_⟩
    rw [pow_add]
    exact (mul_le_of_le_one_right (pow_nonneg (sqF_nonneg _) _)
      (pow_le_one₀ (sqF_nonneg _) hle)).trans he
  refine ⟨0,fun S => ?_,?_⟩
  · change (0 : Matrix (Coord m S) (Coord m Sᶜ) F).rank ≤ n
    rw [Matrix.rank_zero]
    exact Nat.zero_le _
  rw [sub_zero,hX,one_pow]
  exact (one_le_pow₀ hgt.le).trans he

/-- Combining the two implications, with an exponent uniform over both
fields whenever the block constant and the field claim are uniform. -/
theorem local_of_block_estimate (n : ℕ) (hn : 1 ≤ n) (C : ℝ) :
    ∃ p : ℕ, ∀ {F : Type} [NormedField F] {N : ℕ} {K : ℝ}, FieldClaim F n N K →
      ∀ {d : ℕ}, 2 ≤ d → ∀ {m : Fin d → ℕ}, (∀ i, 0 < m i) →
        ∀ X : Arr F m, sqF X = 1 → BlockEstimate n X C →
          ∀ η : ℝ, 0 ≤ η → (∀ S, S.card ≤ n → CutBudget n X S η) →
            ∃ Y : Arr F m, AllCuts n Y ∧
              sqF (X - Y) ^ (N+p) ≤ K * (d : ℝ) ^ (N+p) * η := by
  obtain ⟨p,hp⟩ := iterate_block_estimate n hn C
  refine ⟨p,?_⟩
  intro F inst N K hc d hd m hm X hX step η hη base
  exact hc.local_of_cutwise hd hm hX hη (hp (by omega) X step η hη base)

end SimApprox
end
end

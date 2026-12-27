module

public import SimApprox.Endpoints
public import SimApprox.Scale.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-! # An equivalent sequential form of the coordinate problem

All budgets and errors in this file are squared. The reductions use actual
witnesses, so neither best approximants nor singular values are required.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Filter Topology

/-- A unit array with its format. Neither the number nor the sizes of its
factors need be fixed along a sequence. -/
structure UnitArray (F : Type) [NormedField F] where
  d : ℕ
  hd : 2 ≤ d
  m : Fin d → ℕ
  hm : ∀ i, 0 < m i
  X : Arr F m
  unit : sqF X = 1

/-- The small-budget implication, with exponent k fixed before the format. -/
def Threshold (F : Type) [NormedField F] (n k : ℕ) : Prop :=
  ∀ (x : UnitArray F) (t : ℝ), 0 < t → t ≤ 1 / (k : ℝ) → (x.d : ℝ) * t ≤ 1 →
    Cutwise n x.X (t ^ k) → ∃ Y : Arr F x.m, AllCuts n Y ∧ sqF (x.X - Y) ≤ t

/-- A single exact approximant per tensor on one subsequence suffices.
The scale is arbitrary, and the number of axes may grow moderately. -/
def SequentialClaim (F : Type) [NormedField F] (n : ℕ) : Prop :=
  ∀ (ρ : ℕ → ℝ), IsScale ρ → ∀ x : ℕ → UnitArray F,
    Moderate ρ (fun j => ((x j).d : ℝ)) →
    ∀ η : ℕ → ℝ, (∀ j, 0 ≤ η j) → Small ρ η → (∀ j, Cutwise n (x j).X (η j)) →
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (Y : (j : ℕ) → Arr F (x (φ j)).m),
      (∀ j, AllCuts n (Y j)) ∧ Small (ρ ∘ φ) (fun j => sqF ((x (φ j)).X - Y j))

variable {F : Type} [NormedField F] {n k N : ℕ} {K : ℝ}

theorem Threshold.mono (hu : Threshold F n k) (hk : 1 ≤ k) {l : ℕ} (hkl : k ≤ l) :
    Threshold F n l := by
  intro x t ht hl hd hc
  have htk := hl.trans (one_div_le_one_div_of_le (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr hkl))
  have ht1 : t ≤ 1 := (le_mul_of_one_le_right ht.le (Nat.one_le_cast.mpr hk)).trans
    ((le_div_iff₀ (Nat.cast_pos.mpr hk)).mp htk)
  exact hu x t ht htk hd (cutwise_mono hc (pow_le_pow_of_le_one ht.le ht1 hkl))

private theorem pos_root {η : ℝ} (hη : 0 < η) (hk : 1 ≤ k) :
    ∃ t : ℝ, 0 < t ∧ t ^ k = η := by
  have hk' : k ≠ 0 := Nat.ne_of_gt hk
  have h0 : (0 : ℝ) ≤ max 1 η := zero_le_one.trans (le_max_left _ _)
  have hr : η ∈ Set.Icc ((0 : ℝ) ^ k) (max 1 η ^ k) :=
    ⟨by simpa [zero_pow hk'] using hη.le,
      (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hk')⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc h0 (continuous_id.pow k).continuousOn hr
  refine ⟨t, ht.1.lt_of_ne ?_, he⟩
  rintro rfl
  exact hη.ne ((zero_pow hk').symm.trans he)

/-- Recover (2) from a threshold. Outside the small-budget region the zero
array works because the input is normalized. -/
theorem Threshold.fieldClaim (hu : Threshold F n k) (hk : 1 ≤ k) :
    FieldClaim F n k ((k : ℝ) ^ k) := by
  intro d hd m hm X hX η hη hc
  rcases hη.eq_or_lt with he | he
  · subst η
    exact zero_budget hk _ hc
  obtain ⟨t, ht, rfl⟩ := pos_root he hk
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (by omega)
  have htD : t ≤ (k : ℝ) * d * t :=
    le_mul_of_one_le_left ht.le (one_le_mul_of_one_le_of_one_le hk1 hd1)
  rw [← mul_pow, ← mul_pow]
  by_cases h : t ≤ 1 / (k : ℝ) ∧ (d : ℝ) * t ≤ 1
  · obtain ⟨Y, hY, hle⟩ := hu ⟨d, hd, m, hm, X, hX⟩ t ht h.1 h.2 hc
    exact ⟨Y, hY, pow_le_pow_left₀ (sqF_nonneg _) (hle.trans htD) k⟩
  have hbig : 1 ≤ (k : ℝ) * d * t := by
    by_contra! hsmall
    apply h
    constructor
    · apply (le_div_iff₀ (zero_lt_one.trans_le hk1)).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (zero_le_one.trans hk1) hd1) ht.le).trans hsmall.le
    · rw [mul_assoc] at hsmall
      exact (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hd1) ht.le) hk1).trans hsmall.le
  refine ⟨0, fun S => ?_, ?_⟩
  · have hf : flat S (0 : Arr F m) = 0 := rfl
    rw [hf, Matrix.rank_zero]
    exact Nat.zero_le _
  · rw [sub_zero, hX, one_pow]
    exact one_le_pow₀ hbig

/-- A quantitative estimate even gives solutions along the whole sequence. -/
theorem FieldClaim.sequential (hc : FieldClaim F n N K) (hN : 1 ≤ N) :
    SequentialClaim F n := by
  intro ρ hρ x hd η hη hs hw
  choose Y hY hb using fun j =>
    hc (x j).d (x j).hd (x j).m (x j).hm (x j).X (x j).unit (η j) (hη j) (hw j)
  have he := hs.mul_moderate ((moderate_const hρ K).mul (hd.pow hρ N) hρ) hρ
  refine ⟨id, strictMono_id, Y, hY, fun k => ?_⟩
  filter_upwards [he (k * N)] with j hj
  rw [pow_mul] at hj
  change |sqF ((x j).X - Y j)| ≤ ρ j ^ k
  rw [abs_of_nonneg (sqF_nonneg _)]
  apply (pow_le_pow_iff_left₀ (sqF_nonneg _) (pow_pos (hρ.pos j) _).le (Nat.ne_of_gt hN)).mp
  rw [mul_comm (η j)] at hj
  exact (hb j).trans ((le_abs_self _).trans hj)

/-- Negate the threshold for k = j + 2. The resulting small errors have an
exponent that grows with the original index. -/
theorem SequentialClaim.threshold (hc : SequentialClaim F n) :
    ∃ k : ℕ, 2 ≤ k ∧ Threshold F n k := by
  by_contra hn
  have hbad (j : ℕ) : ¬ Threshold F n (j + 2) := fun h => hn ⟨_, by omega, h⟩
  unfold Threshold at hbad
  push Not at hbad
  choose x ρ hp hu hd hcuts hfail using hbad
  have hρ : IsScale ρ := by
    refine ⟨hp, squeeze_zero (fun j => (hp j).le) hu ?_⟩
    exact tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
  have hm : Moderate ρ (fun j => ((x j).d : ℝ)) :=
    ⟨1, Eventually.of_forall fun j => by simpa only [Nat.abs_cast, pow_one] using hd j⟩
  obtain ⟨φ, _, Y, hY, hs⟩ := hc ρ hρ x hm _ (fun j => (pow_pos (hp j) _).le)
    hρ.small_pow_add_two hcuts
  obtain ⟨j, hj⟩ := (hs 1).exists
  rw [pow_one, abs_of_nonneg (sqF_nonneg _)] at hj
  exact (hfail (φ j) (Y j) (hY j)).not_ge hj

/-- Equivalence with the two-field target, with *one* pair of constants.
This reduction leaves the sequential approximation problem open. -/
theorem simultaneous_iff_sequential (n : ℕ) :
    (∃ (N : ℕ) (K : ℝ), 1 ≤ N ∧ 0 < K ∧ FieldClaim ℝ n N K ∧ FieldClaim ℂ n N K) ↔
      SequentialClaim ℝ n ∧ SequentialClaim ℂ n := by
  constructor
  · rintro ⟨N, K, hn, _, hr, hc⟩
    exact ⟨hr.sequential hn, hc.sequential hn⟩
  · rintro ⟨hr, hc⟩
    obtain ⟨a, ha, hR⟩ := hr.threshold
    obtain ⟨b, hb, hC⟩ := hc.threshold
    have hk : 1 ≤ max a b := by omega
    exact ⟨max a b, _, hk, pow_pos (Nat.cast_pos.mpr hk) _,
      (hR.mono (by omega) (le_max_left _ _)).fieldClaim hk,
      (hC.mono (by omega) (le_max_right _ _)).fieldClaim hk⟩

end SimApprox
end
end

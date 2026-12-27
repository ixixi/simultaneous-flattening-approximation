module

public import SimApprox.Basic

@[expose] public section
namespace SimApprox

variable {𝕂 : Type} [NormedField 𝕂] {d : ℕ} {m : Fin d → ℕ}
  {n : ℕ} {X : Arr 𝕂 m}

theorem sqF_nonneg (Y : Arr 𝕂 m) : 0 ≤ sqF Y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sqF_eq_zero (Y : Arr 𝕂 m) : sqF Y = 0 ↔ Y = 0 := by
  constructor
  · intro h
    funext a
    have ha : ‖Y a‖ ^ 2 ≤ sqF Y := by
      unfold sqF
      exact Finset.single_le_sum (f := fun b : FullIdx m => ‖Y b‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have hzero : ‖Y a‖ ^ 2 = 0 := le_antisymm (h ▸ ha) (sq_nonneg _)
    simpa using hzero
  · rintro rfl
    simp [sqF]

theorem exact_iff : Cutwise n X 0 ↔ AllCuts n X := by
  constructor
  · intro h S
    obtain ⟨Z, hr, he⟩ := h S
    have hx : X = Z :=
      sub_eq_zero.mp ((sqF_eq_zero _).mp (le_antisymm he (sqF_nonneg _)))
    rw [hx]
    exact hr
  · intro h S
    exact ⟨X, h S, by simp [sqF]⟩

/-- The conclusion of (2) at zero error, with the original array as witness. -/
theorem zero_budget {N : ℕ} (hN : 1 ≤ N) (K : ℝ) (h : Cutwise n X 0) :
    ∃ Y : Arr 𝕂 m, AllCuts n Y ∧ sqF (X - Y) ^ N ≤ K * (d : ℝ) ^ N * 0 := by
  refine ⟨X, exact_iff.mp h, ?_⟩
  have h0 : N ≠ 0 := Nat.ne_of_gt hN
  simp [sqF, zero_pow h0]

theorem cutwise_mono {η θ : ℝ} (h : Cutwise n X η) (hle : η ≤ θ) :
    Cutwise n X θ := by
  intro S
  obtain ⟨Z, hr, he⟩ := h S
  exact ⟨Z, hr, he.trans hle⟩

end SimApprox
end

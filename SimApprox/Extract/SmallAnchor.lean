module

public import SimApprox.Extract.Gap
public import SimApprox.Cut.SmallCuts

/-! # A small cut witnessing the active rank

The polynomial loss for testing small sides can be absorbed by increasing
the power of the scale. A rank-r approximation on the resulting cut
retains a uniform lower bound on its distance from lower rank matrices.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Filter

variable {F : Type} [RCLike F] {ρ : ℕ → ℝ}

/-- Detect the obstruction at rank r-1 on a cut with at most r-1 axes. -/
theorem small_anchor_cut (hρ : IsScale ρ) (x : ℕ → UnitArray F)
    (hd : Moderate ρ (fun j => ((x j).d : ℝ)))
    {m : (j : ℕ) → Fin (x j).d → ℕ} (Y : (j : ℕ) → Arr F (m j))
    {r : ℕ} (hr : 1 < r)
    (hgap : ∃ k : ℕ, ∀ᶠ j in atTop, ¬ Cutwise (r-1) (Y j) (ρ j ^ k)) :
    ∃ a : ℕ, ∀ᶠ j in atTop, ∃ P : Finset (Fin (x j).d),
      P.card ≤ r-1 ∧ ¬ CutBudget (r-1) (Y j) P (ρ j ^ a) := by
  obtain ⟨k,hk⟩ := hgap
  obtain ⟨p,hp⟩ := small_sides_field F (r-1) (by omega)
  obtain ⟨b,hb⟩ := hd.pow hρ p
  refine ⟨b+k,?_⟩
  filter_upwards [hk,hb] with j hj hbj
  by_contra! h
  have h0 : 1 ≤ (x j).d := le_trans (by decide : 1 ≤ 2) (x j).hd
  apply hj
  refine cutwise_mono (hp h0 (Y j) _ (pow_pos (hρ.pos _) _).le h) ?_
  have hmod : ((x j).d : ℝ)^p * ρ j^b ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_pos (hρ.pos j) b).le).trans hbj
  rw [pow_add, ← mul_assoc]
  exact mul_le_of_le_one_left (pow_pos (hρ.pos j) k).le hmod

/-- A small perturbation of the tensor preserves a quantitative gap at a fixed cut. -/
theorem anchor_gap_of_budget {d k : ℕ} {m : Fin d → ℕ} {Y Z : Arr F m}
    {P : Finset (Fin d)} {θ γ : ℝ} (hbad : ¬ CutBudget k Y P θ)
    (hz : sqF (Y-Z) ≤ γ) (hγ : 4 * γ ≤ θ)
    (A : Matrix (Coord m P) (Coord m Pᶜ) F) (hA : A.rank ≤ k) :
    γ ≤ matrixSqF (flat P Z - A) := by
  by_contra! h
  let W := (flatEquiv F m P).symm A
  have hw : flat P W = A := (flatEquiv F m P).apply_symm_apply _
  apply hbad
  refine ⟨W, by rwa [hw], ?_⟩
  have he : sqF (Z-W) ≤ γ := by
    rw [sqF_sub_eq_sum_flat P, hw]
    exact h.le
  apply (sqF_triangle_sq Y Z W).trans
  linarith only [hz,he,hγ]

/-- One additional approximation of the same accuracy costs a factor of four. -/
theorem cutwise_near {d r : ℕ} {m : Fin d → ℕ} {Y Z : Arr F m} {δ : ℝ}
    (hY : Cutwise r Y δ) (hz : sqF (Y-Z) ≤ δ) : Cutwise r Z (δ * 4) := by
  have hz' : sqF (Z-Y) ≤ δ := by simpa only [sqF, Pi.sub_apply, norm_sub_rev] using hz
  intro S
  obtain ⟨V,hV,he⟩ := hY S
  refine ⟨V,hV,(sqF_triangle_sq Z Y V).trans ?_⟩
  linarith only [hz', he]

/-- Choose a rank-r approximation on the small cut, keeping negligible error
on every cut. All data are defined even before the eventual bounds take effect. -/
theorem small_anchor (hρ : IsScale ρ) (x : ℕ → UnitArray F)
    (hd : Moderate ρ (fun j => ((x j).d : ℝ)))
    (Y : (j : ℕ) → Arr F (x j).m)
    (hy : Small ρ (fun j => sqF ((x j).X - Y j))) {r : ℕ} (hr : 1 < r)
    {δ : ℕ → ℝ} (hδ : ∀ j, 0 ≤ δ j) (hs : Small ρ δ)
    (ht : ∀ j, Cutwise r (Y j) (δ j))
    (hgap : ∃ k : ℕ, ∀ᶠ j in atTop, ¬ Cutwise (r-1) (Y j) (ρ j ^ k)) :
    ∃ (a : ℕ) (P : (j : ℕ) → Finset (Fin (x j).d)) (Z : (j : ℕ) → Arr F (x j).m)
      (ε : ℕ → ℝ),
      (∀ j, (P j).card ≤ r-1) ∧ (∀ j, (flat (P j) (Z j)).rank ≤ r) ∧
      (∀ j, sqF (Y j - Z j) ≤ δ j) ∧
      (∀ j, 0 ≤ ε j) ∧ Small ρ ε ∧ (∀ j, Cutwise r (Z j) (ε j)) ∧
      Small ρ (fun j => sqF ((x j).X - Z j)) ∧
      ∀ᶠ j in atTop, matrixSqF (flat (P j) (Z j)) ≤ 4 ∧
        ∀ A : Matrix (Coord (x j).m (P j)) (Coord (x j).m (P j)ᶜ) F,
          A.rank ≤ r-1 → ρ j ^ (a+1) ≤ matrixSqF (flat (P j) (Z j) - A) := by
  classical
  obtain ⟨a,hP⟩ := small_anchor_cut hρ x hd (m := fun j => (x j).m) Y hr hgap
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.1 hP
  have exist (j : ℕ) : ∃ P : Finset (Fin (x j).d), P.card ≤ r-1 ∧
      (j₀ ≤ j → ¬ CutBudget (r-1) (Y j) P (ρ j ^ a)) := by
    by_cases h : j₀ ≤ j
    · obtain ⟨P,hp,hb⟩ := hj₀ j h
      exact ⟨P,hp,fun _ => hb⟩
    exact ⟨∅,by simp, fun h' => (h h').elim⟩
  choose P hcard hbad using exist
  choose Z hZ he using fun j => ht j (P j)
  have hx : Small ρ (fun j => sqF ((x j).X - Z j)) := by
    apply ((hy.add hs hρ).mul_moderate (moderate_const hρ 2) hρ).mono
    filter_upwards with j
    rw [abs_of_nonneg (sqF_nonneg _), mul_comm]
    refine (sqF_triangle_sq _ (Y j) _).trans (le_trans ?_ (le_abs_self _))
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (he j)) (by norm_num)
  refine ⟨a,P,Z,fun j => δ j * 4,hcard,hZ,he,fun j => mul_nonneg (hδ j) (by norm_num),
    hs.mul_moderate (moderate_const hρ 4) hρ, fun j => cutwise_near (ht j) (he j),hx,?_⟩
  filter_upwards [eventually_ge_atTop j₀, hs (a+1), hx 0,
    hρ.tendsto.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with j hj hb hxj hq
  constructor
  · rw [matrixSqF, ← sqF_eq_sum_flat]
    have h0 := sqF_triangle_sq (0 : Arr F (x j).m) (x j).X (Z j)
    have hneg (W : Arr F (x j).m) : sqF (0 - W) = sqF W := by simp [sqF]
    rw [hneg, hneg, (x j).unit] at h0
    rw [pow_zero,abs_of_nonneg (sqF_nonneg _)] at hxj
    linarith only [h0,hxj]
  · apply anchor_gap_of_budget (hbad j hj) ((he j).trans ((le_abs_self _).trans hb))
    rw [pow_succ]
    nlinarith only [mul_nonneg (pow_pos (hρ.pos j) a).le (show 0 ≤ 1-4*ρ j by linarith only [hq])]

end SimApprox
end
end

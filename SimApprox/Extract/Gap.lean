module

public import SimApprox.RankOne
public import SimApprox.Scale.Reduction

/-! # Selecting the active rank

Work directly with separate witnesses at each cut. Minimality is taken
over all subsequences. A further diagonal selection rules out arbitrarily
small budgets at the preceding rank. The case of rank one is discharged
by the singleton projections. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Filter

variable {F : Type} [RCLike F] {ρ : ℕ → ℝ} {n : ℕ}

theorem sqF_triangle_sq {d : ℕ} {m : Fin d → ℕ} (X Y Z : Arr F m) :
    sqF (X - Z) ≤ 2 * (sqF (X - Y) + sqF (Y - Z)) := by
  rw [sqF_sub_eq_sum_flat ∅, sqF_sub_eq_sum_flat ∅ X Y, sqF_sub_eq_sum_flat ∅ Y Z]
  exact matrixSqF_sub_le (flat ∅ X) (flat ∅ Y) (flat ∅ Z)

/-- The first positive rank admitting negligible budgets along a subsequence. -/
theorem select_active_rank (hn : 1 ≤ n) (hρ : IsScale ρ) (x : ℕ → UnitArray F)
    (Y : (j : ℕ) → Arr F (x j).m) {η : ℕ → ℝ} (hp : ∀ j, 0 ≤ η j) (hs : Small ρ η)
    (h : ∀ j, Cutwise n (Y j) (η j)) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ n ∧ ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (δ : ℕ → ℝ),
      (∀ j, 0 ≤ δ j) ∧ Small (ρ ∘ φ) δ ∧ (∀ j, Cutwise r (Y (φ j)) (δ j)) ∧
      (1 < r → ∃ k : ℕ, ∀ᶠ j in atTop, ¬ Cutwise (r-1) (Y (φ j)) (ρ (φ j) ^ k)) := by
  classical
  let P (r : ℕ) := 1 ≤ r ∧ ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (δ : ℕ → ℝ),
    (∀ j, 0 ≤ δ j) ∧ Small (ρ ∘ φ) δ ∧ ∀ j, Cutwise r (Y (φ j)) (δ j)
  have hn' : P n := ⟨hn,id,strictMono_id,η,hp,hs,h⟩
  have hex : ∃ r, P r := ⟨n,hn'⟩
  let r := Nat.find hex
  obtain ⟨hr,φ,hφ,δ,hδ,hd,hc⟩ := (show P r from Nat.find_spec hex)
  refine ⟨r,hr,Nat.find_min' hex hn',φ,hφ,δ,hδ,hd,hc,?_⟩
  intro hr'
  by_contra hb
  have hf : ∀ k : ℕ, ∃ᶠ j in atTop, Cutwise (r-1) (Y (φ j)) (ρ (φ j) ^ k) :=
    fun k => by
      simpa only [not_not] using not_eventually.mp (show ¬ ∀ᶠ j in atTop,
        ¬ Cutwise (r-1) (Y (φ j)) (ρ (φ j) ^ k) from fun hk => hb ⟨k,hk⟩)
  obtain ⟨ψ,hψ,ht⟩ := extraction_forall_of_frequently hf
  have hq := hρ.subseq (hφ.comp hψ)
  exact Nat.find_min hex (show r-1 < r by omega)
    ⟨by omega,φ ∘ ψ,hφ.comp hψ,fun j => ρ (φ (ψ j)) ^ j,fun j => (pow_pos (hρ.pos _) _).le,
      small_of_growing_power hq tendsto_id (Eventually.of_forall fun j =>
        (abs_of_pos (pow_pos (hρ.pos _) _)).le),ht⟩

/-- Remaining case of the sequential criterion. The projected arrays Y
have bounded singleton ranks, negligible errors at r and an eventual
power obstruction at r-1. Their local coordinate spaces may be large. -/
def GapClaim (F : Type) [RCLike F] (n : ℕ) : Prop :=
  ∀ (ρ : ℕ → ℝ), IsScale ρ → ∀ x : ℕ → UnitArray F,
    Moderate ρ (fun j => ((x j).d : ℝ)) →
    ∀ Y : (j : ℕ) → Arr F (x j).m,
    (∀ j, ∀ i : Fin (x j).d, (flat {i} (Y j)).rank ≤ n) →
    Small ρ (fun j => sqF ((x j).X - Y j)) →
    ∀ r : ℕ, 1 < r → r ≤ n → ∀ δ : ℕ → ℝ, (∀ j, 0 ≤ δ j) → Small ρ δ →
    (∀ j, Cutwise r (Y j) (δ j)) →
    (∃ k : ℕ, ∀ᶠ j in atTop, ¬ Cutwise (r-1) (Y j) (ρ j ^ k)) →
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (Z : (j : ℕ) → Arr F (x (φ j)).m),
      (∀ j, AllCuts n (Z j)) ∧ Small (ρ ∘ φ) (fun j => sqF (Y (φ j) - Z j))

private theorem small_triangle (hρ : IsScale ρ) {x : ℕ → UnitArray F}
    (X Y Z : (j : ℕ) → Arr F (x j).m)
    (ha : Small ρ (fun j => sqF (X j - Y j))) (hb : Small ρ (fun j => sqF (Y j - Z j))) :
    Small ρ (fun j => sqF (X j - Z j)) := by
  apply ((ha.add hb hρ).mul_moderate (moderate_const hρ 2) hρ).mono
  filter_upwards with j
  rw [abs_of_nonneg (sqF_nonneg _), mul_comm]
  exact (sqF_triangle_sq _ _ _).trans (le_abs_self _)

theorem GapClaim.sequential (hgap : GapClaim F n) (hn : 1 ≤ n) :
    SequentialClaim F n := by
  intro ρ hρ x hd η hp hs h
  choose Y hy he hc using fun j => project_cutwise (h j)
  have hy' : Small ρ (fun j => sqF ((x j).X - Y j)) := by
    apply (hs.mul_moderate hd hρ).mono
    filter_upwards with j
    rw [abs_of_nonneg (sqF_nonneg _), mul_comm]
    exact (he j).trans (le_abs_self _)
  obtain ⟨r,hr,hrn,φ,hφ,δ,hδ,hd',ht,hb⟩ := select_active_rank hn hρ x Y hp hs hc
  rcases hr.eq_or_lt with h1|h1
  · subst r
    choose Z hZ hz using fun j => simultaneous_rank_one (X := Y (φ j))
      (fun _ => δ j) (fun i => ht j {i})
    refine ⟨φ,hφ,Z,fun j S => (hZ j S).trans hn,?_⟩
    apply small_triangle (x := x ∘ φ) (hρ.subseq hφ) _ (fun j => Y (φ j)) Z (hy'.subseq hφ)
    apply (hd'.mul_moderate (hd.subseq hφ) (hρ.subseq hφ)).mono
    filter_upwards with j
    rw [abs_of_nonneg (sqF_nonneg _)]
    exact le_trans (by simpa [Function.comp, mul_comm] using hz j) (le_abs_self _)
  obtain ⟨ψ,hψ,Z,hZ,hz⟩ := hgap (ρ ∘ φ) (hρ.subseq hφ) (x ∘ φ) (hd.subseq hφ)
    (fun j => Y (φ j)) (fun j => hy (φ j)) (hy'.subseq hφ) r h1 hrn δ hδ hd' ht (hb h1)
  exact ⟨φ ∘ ψ,hφ.comp hψ,Z,hZ,small_triangle (x := x ∘ (φ ∘ ψ)) (hρ.subseq (hφ.comp hψ))
    (fun j => (x (φ (ψ j))).X) (fun j => Y (φ (ψ j))) Z (hy'.subseq (hφ.comp hψ)) hz⟩

theorem SequentialClaim.gap (hc : SequentialClaim F n) : GapClaim F n := by
  intro ρ hρ x hd Y _ hy r _ hr δ hδ hs ht _
  let η := fun j => (sqF ((x j).X - Y j) + δ j) * 2
  have hp : ∀ j, 0 ≤ η j := fun j =>
    mul_nonneg (add_nonneg (sqF_nonneg _) (hδ j)) (by norm_num)
  have hη : Small ρ η := (hy.add hs hρ).mul_moderate (moderate_const hρ 2) hρ
  have hw : ∀ j, Cutwise n (x j).X (η j) := by
    intro j S
    obtain ⟨V,hV,he⟩ := ht j S
    refine ⟨V,hV.trans hr,(sqF_triangle_sq _ (Y j) _).trans ?_⟩
    unfold η
    rw [mul_comm]
    gcongr
  obtain ⟨φ,hφ,Z,hZ,hz⟩ := hc ρ hρ x hd η hp hη hw
  have hy' : Small ρ (fun j => sqF (Y j - (x j).X)) := by
    simpa only [sqF, Pi.sub_apply, norm_sub_rev] using hy
  exact ⟨φ,hφ,Z,hZ,small_triangle (x := x ∘ φ) (hρ.subseq hφ)
    (fun j => Y (φ j)) (fun j => (x (φ j)).X) Z (hy'.subseq hφ) hz⟩

/-- This is an equivalence. The cases of the gap criterion for r ≥ 2
still require the extraction and reconstruction arguments. -/
theorem simultaneous_iff_gap {n : ℕ} (hn : 1 ≤ n) :
    (∃ (N : ℕ) (K : ℝ), 1 ≤ N ∧ 0 < K ∧ FieldClaim ℝ n N K ∧ FieldClaim ℂ n N K) ↔
      GapClaim ℝ n ∧ GapClaim ℂ n := by
  rw [simultaneous_iff_sequential]
  exact ⟨fun h => ⟨h.1.gap,h.2.gap⟩, fun h => ⟨h.1.sequential hn,h.2.sequential hn⟩⟩

end SimApprox
end
end

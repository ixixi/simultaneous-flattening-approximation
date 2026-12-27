module

public import Mathlib.Analysis.Complex.Basic

/-! # Power estimates along a sequence

The absolute values allow signed residuals. A change of indices acts on both
sequences. In particular, passing to a subsequence never resets an exponent
that depends on the original index.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Filter Topology

/-- A positive scale tending to zero. -/
structure IsScale (ρ : ℕ → ℝ) : Prop where
  pos : ∀ j, 0 < ρ j
  tendsto : Tendsto ρ atTop (𝓝 0)

/-- Smaller in absolute value than every fixed power, eventually. -/
def Small (ρ u : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ᶠ j in atTop, |u j| ≤ ρ j ^ k

/-- Growth bounded by a fixed inverse power. -/
def Moderate (ρ u : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, ∀ᶠ j in atTop, |u j| * ρ j ^ k ≤ 1

/-- Absolute value bounded below by a fixed power. -/
def Apart (ρ u : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, ∀ᶠ j in atTop, ρ j ^ k ≤ |u j|

variable {ρ u v : ℕ → ℝ} {φ : ℕ → ℕ}

theorem IsScale.subseq (h : IsScale ρ) (hφ : StrictMono φ) : IsScale (ρ ∘ φ) :=
  ⟨fun j => h.pos (φ j), h.tendsto.comp hφ.tendsto_atTop⟩

theorem Small.subseq (h : Small ρ u) (hφ : StrictMono φ) : Small (ρ ∘ φ) (u ∘ φ) :=
  fun k => hφ.tendsto_atTop.eventually (h k)

theorem Moderate.subseq (h : Moderate ρ u) (hφ : StrictMono φ) :
    Moderate (ρ ∘ φ) (u ∘ φ) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hφ.tendsto_atTop.eventually hk⟩

theorem Apart.subseq (h : Apart ρ u) (hφ : StrictMono φ) : Apart (ρ ∘ φ) (u ∘ φ) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hφ.tendsto_atTop.eventually hk⟩

theorem IsScale.eventually_lt_one (h : IsScale ρ) : ∀ᶠ j in atTop, ρ j < 1 :=
  h.tendsto.eventually_lt_const zero_lt_one

theorem small_of_growing_power (h : IsScale ρ) {e : ℕ → ℕ} (he : Tendsto e atTop atTop)
    (hu : ∀ᶠ j in atTop, |u j| ≤ ρ j ^ e j) : Small ρ u := by
  intro k
  filter_upwards [hu, h.eventually_lt_one, he.eventually (eventually_ge_atTop k)]
    with j hj h1 hk
  exact hj.trans (pow_le_pow_of_le_one (h.pos j).le h1.le hk)

theorem IsScale.small_pow_add_two (h : IsScale ρ) :
    Small ρ (fun j => ρ j ^ (j + 2)) := by
  intro k
  filter_upwards [h.eventually_lt_one, eventually_ge_atTop k] with j hj hkj
  rw [abs_of_pos (pow_pos (h.pos j) _)]
  exact pow_le_pow_of_le_one (h.pos j).le hj.le (hkj.trans (Nat.le_add_right j 2))

theorem Apart.not_small (hu : Apart ρ u) (h : IsScale ρ) : ¬ Small ρ u := by
  obtain ⟨k, hk⟩ := hu
  intro hs
  obtain ⟨j, hj, hj', h1⟩ := (hk.and ((hs (k + 1)).and h.eventually_lt_one)).exists
  rw [pow_succ] at hj'
  exact (mul_lt_of_lt_one_right (pow_pos (h.pos j) k) h1).not_ge (hj.trans hj')

theorem IsScale.not_small (h : IsScale ρ) : ¬ Small ρ ρ :=
  Apart.not_small ⟨1, Eventually.of_forall fun j => by rw [pow_one]; exact le_abs_self _⟩ h

theorem apart_subseq_of_not_small (hu : ¬ Small ρ u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Apart (ρ ∘ φ) (u ∘ φ) := by
  obtain ⟨k, hk⟩ := not_forall.mp hu
  obtain ⟨φ, hφ, hbound⟩ := extraction_of_frequently_atTop (not_eventually.mp hk)
  exact ⟨φ, hφ, k, Eventually.of_forall fun j => le_of_not_ge (hbound j)⟩

/-- The converse extraction is diagonal. This is used for the derivative in
the proof of the polynomial lifting lemma. -/
theorem small_subseq_of_not_apart (h : IsScale ρ) (hu : ¬ Apart ρ u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Small (ρ ∘ φ) (u ∘ φ) := by
  have hf : ∀ k : ℕ, ∃ᶠ j in atTop, ¬ ρ j ^ k ≤ |u j| :=
    fun k => not_eventually.mp (fun hk => hu ⟨k, hk⟩)
  obtain ⟨φ, hφ, hb⟩ := extraction_forall_of_frequently hf
  exact ⟨φ, hφ, small_of_growing_power (h.subseq hφ) tendsto_id
    (Eventually.of_forall fun j => le_of_not_ge (hb j))⟩

theorem scale_dichotomy (ρ u : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (Small (ρ ∘ φ) (u ∘ φ) ∨ Apart (ρ ∘ φ) (u ∘ φ)) := by
  by_cases hu : Small ρ u
  · exact ⟨id, strictMono_id, .inl hu⟩
  obtain ⟨φ, hφ, ha⟩ := apart_subseq_of_not_small hu
  exact ⟨φ, hφ, .inr ha⟩

/-- Choose just one subsequence for a fixed finite family of tests. -/
theorem finite_scale_dichotomy {ι : Type*} [Finite ι] (ρ : ℕ → ℝ) (f : ι → ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, Small (ρ ∘ φ) (f i ∘ φ) ∨ Apart (ρ ∘ φ) (f i ∘ φ) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ s, Small (ρ ∘ φ) (f i ∘ φ) ∨ Apart (ρ ∘ φ) (f i ∘ φ) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨φ, hφ, hs⟩ := ih
    obtain ⟨ψ, hψ, ha⟩ := scale_dichotomy (ρ ∘ φ) (f a ∘ φ)
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ha
    · exact (hs i hi).imp (fun b => b.subseq hψ) (fun b => b.subseq hψ)

/-- Finite labels (for example sizes of the exceptional blocks) can be fixed
on all terms of a further subsequence. -/
theorem stabilize_finite {ι : Type*} [Finite ι] (f : ℕ → ι) :
    ∃ (a : ι) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ j, f (φ j) = a := by
  have hf : ∃ᶠ j in atTop, ∃ a, f j = a :=
    (Eventually.of_forall fun j => ⟨f j, rfl⟩).frequently
  obtain ⟨a, ha⟩ := frequently_exists.mp hf
  exact ⟨a, extraction_of_frequently_atTop ha⟩

end SimApprox
end
end

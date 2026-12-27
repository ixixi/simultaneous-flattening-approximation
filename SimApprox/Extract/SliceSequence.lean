module

public import SimApprox.Extract.PairEstimate

/-! # Uniform slice relations along a reference sequence

Discard a finite initial segment so that both perturbation estimates
apply at every remaining index. Record common bounds for all the
entries of the active matrices and of their cross-site commutators. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Filter

variable {F : Type} [RCLike F] {n r d : ℕ} {c γ R ε : ℝ}

/-- The original reference cut, its enumerated complementary axes and
the fitted matrices in a common product basis. -/
structure SliceStage (X : Arr F (fun _ : Fin d => n)) (r : ℕ) (a₀ : Fin n)
    (γ c R ε : ℝ) where
  P : Finset (Fin d)
  e : Fin Pᶜ.card ≃ ↥Pᶜ
  L : Matrix (Coord (fun _ => n) P) (Fin r) F
  U : Matrix (FullIdx (fun _ : Fin Pᶜ.card => n)) (Fin r) F
  E : Finset (Fin Pᶜ.card)
  D : Fin Pᶜ.card → Matrix (Fin n) (Fin n) F
  M : Fin Pᶜ.card → Fin n → Matrix (Fin r) (Fin r) F
  cardP : P.card ≤ r - 1
  factor : referenceRows e X = U * Lᵀ
  frame : Lᴴ * L = 1
  norm : matrixSqF U ≤ 4
  lower : SliceLower U γ
  cardE : E.card ≤ 2 * (r - 1)
  unitary : ∀ i, (D i)ᴴ * D i = 1
  fit : SliceRelations (rowMap D * U) a₀ E M (c * γ) R ε

namespace SliceStage
variable {X : Arr F (fun _ : Fin d => n)} {a₀ : Fin n}
    (Y : SliceStage X r a₀ γ c R ε)

/-- Numerical bounds for all active coefficients and pairs at this stage. -/
def EntryBounds (B τ : ℝ) : Prop :=
  1 ≤ B ∧ 0 ≤ τ ∧
    (∀ i ∉ Y.E, ∀ a x y, ‖Y.M i a x y‖ ≤ B) ∧
    ∀ i ∉ Y.E, ∀ j ∉ Y.E, i ≠ j → ∀ a b x y,
      ‖(Y.M i a * Y.M j b - Y.M j b * Y.M i a) x y‖ ≤ τ

private theorem norm_entry (A : Matrix (Fin r) (Fin r) F) (i j : Fin r) :
    ‖A i j‖ ^ 2 ≤ matrixSqF A := by
  apply le_trans _ (Finset.single_le_sum
    (f := fun u => ∑ v, ‖A u v‖ ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun v => ‖A i v‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem entry_bounds (hδ : 0 < c * γ) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hsmall : 4 * ((n : ℝ) ^ 2 * (2 * (ε + ε * R))) ≤ c * γ) :
    Y.EntryBounds (1 + Real.sqrt R)
      (Real.sqrt (32 * ((n : ℝ) ^ 2 * R ^ 2) * (ε + ε * R) / (c * γ))) := by
  refine ⟨le_add_of_nonneg_right (Real.sqrt_nonneg _), Real.sqrt_nonneg _, ?_, ?_⟩
  · intro i hi a x y
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt ((norm_entry _ _ _).trans (Y.fit.bound i hi a))
  intro i hi j hj hij a b x y
  rw [← Real.sqrt_sq (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  exact (norm_entry _ _ _).trans ((le_div_iff₀' hδ).mpr
    (Y.fit.commutator hδ hR hε hsmall hij hi hj a b))

end SliceStage

variable {ρ η : ℕ → ℝ}

private theorem moderate_times_small {u v : ℕ → ℝ} (hρ : IsScale ρ)
    (hu : Moderate ρ u) (hv : Small ρ v) : Small ρ (fun j => u j * v j) := by
  simpa only [mul_comm] using hv.mul_moderate hu hρ

theorem slice_scale_bounds (hρ : IsScale ρ) (a n : ℕ) (hc : 0 < c) (hs : Small ρ η) :
    let δ := fun j => c * ρ j ^ a
    let R := fun j => sliceMatrixBound (δ j) (η j)
    let ε := fun j => sliceErrorBound (δ j) (η j)
    let ξ := fun j => ε j + ε j * R j
    Moderate ρ R ∧ Small ρ ε ∧ Moderate ρ (fun j => 1 + Real.sqrt (R j)) ∧
    Small ρ (fun j => Real.sqrt (32 * ((n : ℝ) ^ 2 * R j ^ 2) * ξ j / δ j)) ∧
    ∀ᶠ j in atTop, 4 * η j ≤ δ j ∧ 4 * ((n : ℝ) ^ 2 * (2 * ξ j)) ≤ δ j := by
  intro δ R ε ξ
  have hp (j) : 0 < δ j := mul_pos hc (pow_pos (hρ.pos j) _)
  have ha : Apart ρ δ := by
    refine ⟨a + 1, ?_⟩
    filter_upwards [hρ.tendsto.eventually_lt_const hc] with j hj
    rw [abs_of_pos (hp j), pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hj.le (pow_pos (hρ.pos j) a).le
  have hi := ha.moderate_inv hρ
  have hR : Moderate ρ R := by
    simp only [R, sliceMatrixBound, div_eq_mul_inv]
    exact ((moderate_const hρ 8).mul ((moderate_const hρ 4).add hs.moderate hρ) hρ).mul hi hρ
  have hε : Small ρ ε := moderate_times_small hρ (moderate_const hρ 2)
    (hs.add (hs.mul_moderate hR hρ) hρ)
  have hξ : Small ρ ξ := hε.add (hε.mul_moderate hR hρ) hρ
  have hle (u : ℕ → ℝ) (hu : Small ρ u) : ∀ᶠ j in atTop, u j ≤ δ j := by
    obtain ⟨k,hk⟩ := ha
    filter_upwards [hu k, hk] with j h₁ h₂
    rw [abs_of_pos (hp j)] at h₂
    exact (le_abs_self _).trans (h₁.trans h₂)
  refine ⟨hR,hε,(moderate_const hρ 1).add (hR.sqrt hρ) hρ,?_,?_⟩
  · simp only [div_eq_mul_inv]
    apply Small.sqrt _ hρ
    exact (moderate_times_small hρ ((moderate_const hρ 32).mul
      ((moderate_const hρ ((n : ℝ) ^ 2)).mul (hR.pow hρ 2) hρ) hρ) hξ).mul_moderate hi hρ
  exact (hle _ (moderate_times_small hρ (moderate_const hρ 4) hs)).and
    (hle _ (moderate_times_small hρ (moderate_const hρ 4)
      (moderate_times_small hρ (moderate_const hρ ((n : ℝ) ^ 2))
        (moderate_times_small hρ (moderate_const hρ 2) hξ))))

/-- The uniform conclusions of the slice lemma, starting with a sequence
of reference cuts and a negligible budget on all cuts. -/
theorem reference_slices {d : ℕ → ℕ} (hρ : IsScale ρ) (hr : 0 < r) (a₀ : Fin n)
    (a : ℕ) (hη : ∀ j, 0 ≤ η j) (hs : Small ρ η)
    (X : (j : ℕ) → Arr F (fun _ : Fin (d j) => n))
    (href : ∀ j, ReferenceCut r (X j) (ρ j ^ a)) (hcut : ∀ j, Cutwise r (X j) (η j)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (c : ℝ) (_ : 0 < c) (R ε B τ : ℕ → ℝ)
      (Y : (j : ℕ) → SliceStage (X (φ j)) r a₀ (ρ (φ j) ^ a) c (R j) (ε j)),
      Moderate (ρ ∘ φ) R ∧ Small (ρ ∘ φ) ε ∧
      Moderate (ρ ∘ φ) B ∧ Small (ρ ∘ φ) τ ∧ ∀ j, (Y j).EntryBounds (B j) (τ j) := by
  obtain ⟨c,hc,hblock⟩ := uniform_block_field F hr 2 n
  let δ := fun j => c * ρ j ^ a
  let R := fun j => sliceMatrixBound (δ j) (η j)
  let ε := fun j => sliceErrorBound (δ j) (η j)
  let B := fun j => 1 + Real.sqrt (R j)
  let τ := fun j => Real.sqrt
    (32 * ((n : ℝ) ^ 2 * R j ^ 2) * (ε j + ε j * R j) / δ j)
  obtain ⟨hR,hε,hB,hτ,hev⟩ := slice_scale_bounds hρ a n hc hs
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp hev
  let φ := fun j => j₀ + j
  have hφ : StrictMono φ := fun _ _ hij => Nat.add_lt_add_left hij _
  have hstage (j : ℕ) :
      ∃ Y : SliceStage (X (φ j)) r a₀ (ρ (φ j) ^ a) c (R (φ j)) (ε (φ j)),
        Y.EntryBounds (B (φ j)) (τ (φ j)) := by
    obtain ⟨h₁,h₂⟩ := hj₀ (φ j) (Nat.le_add_right _ _)
    have hγ := pow_pos (hρ.pos (φ j)) a
    have hη' := hη (φ j)
    obtain ⟨P,e,L,U,E,D,M,hp,hz,hl,hu,hmin,he,hd,hfit⟩ :=
      (href (φ j)).sliceFamily (hcut (φ j)) a₀ hγ hc hblock hη' h₁
    let Y : SliceStage (X (φ j)) r a₀ (ρ (φ j) ^ a) c (R (φ j)) (ε (φ j)) :=
      ⟨P,e,L,U,E,D,M,hp,hz,hl,hu,hmin,he,hd,hfit⟩
    have hr' : 0 ≤ R (φ j) := by unfold R sliceMatrixBound δ; positivity
    have he' : 0 ≤ ε (φ j) := by
      change 0 ≤ 2 * (η (φ j) + η (φ j) * R (φ j))
      positivity
    exact ⟨Y, Y.entry_bounds (mul_pos hc hγ) hr' he' h₂⟩
  choose Y hY using hstage
  exact ⟨φ,hφ,c,hc,R ∘ φ,ε ∘ φ,B ∘ φ,τ ∘ φ,Y,
    hR.subseq hφ,hε.subseq hφ,hB.subseq hφ,hτ.subseq hφ,hY⟩

end SimApprox
end
end

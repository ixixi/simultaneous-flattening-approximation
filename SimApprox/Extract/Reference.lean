module

public import SimApprox.Extract.Bounded
public import SimApprox.Extract.SmallAnchor
public import SimApprox.Extract.Factor

/-! # The reference cut in Section 4

The transposed P flattening has rows on the complement of P. The
lower bound is given on every unit vector and uses squared norms.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Filter

variable {F : Type} [RCLike F] {d r n : ℕ} {m : Fin d → ℕ}

/-- Equation (5) with a power lower bound on the squared least singular value. -/
def ReferenceCut (r : ℕ) (Z : Arr F m) (γ : ℝ) : Prop :=
  ∃ (P : Finset (Fin d)) (L : Matrix (Coord m P) (Fin r) F)
    (U : Matrix (Coord m Pᶜ) (Fin r) F),
    P.card ≤ r-1 ∧ (flat P Z)ᵀ = U * Lᵀ ∧ Lᴴ * L = 1 ∧ matrixSqF U ≤ 4 ∧
    ∀ v : Fin r → F, (∑ i, ‖v i‖ ^ 2) = 1 → γ ≤ ∑ i, ‖U.mulVec v i‖ ^ 2

private theorem energy_upper (X Y : Arr F m) :
    sqF Y ≤ 3/2 * sqF X + 3 * sqF (X-Y) := by
  unfold sqF
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.sub_apply]
  have he : ‖Y i‖ ≤ ‖X i‖ + ‖X i - Y i‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (X i) (X i - Y i)
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    (by nlinarith only [sq_nonneg (‖X i‖ - 2 * ‖X i - Y i‖)])

theorem reference_of_anchor {W : Arr F m} (hr : 1 < r) {δ γ θ : ℝ}
    (hγ : 0 < γ) (he : 4 * γ ≤ θ) (hδ : δ ≤ γ) (hW : 3/2 * sqF W + 3 * δ ≤ 4)
    (ht : Cutwise r W δ) {P : Finset (Fin d)} (hp : P.card ≤ r-1)
    (hbad : ¬ CutBudget (r-1) W P θ) :
    ∃ Z : Arr F m, sqF (W-Z) ≤ δ ∧ Cutwise r Z (δ * 4) ∧ ReferenceCut r Z γ := by
  obtain ⟨Z,hz,herr⟩ := ht P
  obtain ⟨L,U,hL,hZ,hU,hmin⟩ := exists_gap_factor (flat P Z) (by omega : 0 < r) hz hγ
    (anchor_gap_of_budget hbad (herr.trans hδ) he)
  refine ⟨Z,herr,cutwise_near ht herr,P,L,U,hp,?_,hL,?_,hmin⟩
  · rw [hZ, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hU, matrixSqF, ← sqF_eq_sum_flat]
  linarith only [energy_upper W Z,hW,herr]

variable {ρ : ℕ → ℝ}

/-- The full reference-cut reduction, with the cost of decoding any
subsequent common approximation into the original coordinates. -/
theorem reference_cut (hρ : IsScale ρ) (x : ℕ → UnitArray F)
    (hd : Moderate ρ (fun j => ((x j).d : ℝ)))
    (Y : (j : ℕ) → Arr F (x j).m)
    (hy : ∀ j, ∀ i : Fin (x j).d, (flat {i} (Y j)).rank ≤ n)
    (hx : Small ρ (fun j => sqF ((x j).X - Y j))) (hr : 1 < r)
    {δ : ℕ → ℝ} (hs : Small ρ δ) (ht : ∀ j, Cutwise r (Y j) (δ j))
    (hgap : ∃ k : ℕ, ∀ᶠ j in atTop, ¬ Cutwise (r-1) (Y j) (ρ j ^ k)) :
    ∃ a : ℕ, ∀ᶠ j in atTop, ∃ Z : Arr F (fun _ : Fin (x j).d => n),
      ReferenceCut r Z (ρ j ^ a) ∧ Cutwise r Z (δ j * 4) ∧
      ∀ V : Arr F (fun _ : Fin (x j).d => n), AllCuts n V →
        ∃ T : Arr F (x j).m, AllCuts n T ∧ sqF (Y j-T) ≤ 2 * (δ j + sqF (Z-V)) := by
  choose W hW heq hback using fun j => bounded_coordinates (Y j) (hy j)
  obtain ⟨k,hk⟩ := hgap
  have hg : ∀ᶠ j in atTop, ¬ Cutwise (r-1) (W j) (ρ j ^ k) :=
    hk.mono fun j hj h => hj ((heq j _ _).mp h)
  obtain ⟨a,ha⟩ := small_anchor_cut hρ x hd (m := fun _ _ => n) W hr ⟨k,hg⟩
  refine ⟨a+1,?_⟩
  filter_upwards [ha,hs (a+1),hρ.tendsto.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    (hx.tendsto hρ).eventually_lt_const (by norm_num : (0:ℝ)<1/8),
    (hs.tendsto hρ).eventually_lt_const (by norm_num : (0:ℝ)<1/8)]
    with j hj hδ hq hu hv
  obtain ⟨P,hp,hbad⟩ := hj
  have he : 4 * ρ j ^ (a+1) ≤ ρ j ^ a := by
    rw [pow_succ]
    nlinarith only [mul_nonneg (pow_pos (hρ.pos j) a).le (show 0 ≤ 1-4*ρ j by linarith only [hq])]
  have hw : 3/2 * sqF (W j) + 3 * δ j ≤ 4 := by
    rw [hW]
    have h := energy_upper (x j).X (Y j)
    rw [(x j).unit] at h
    linarith only [h,hu,hv]
  obtain ⟨Z,hz,hc,href⟩ := reference_of_anchor hr (pow_pos (hρ.pos j) _) he
    ((le_abs_self _).trans hδ) hw ((heq j _ _).mpr (ht j)) hp hbad
  refine ⟨Z,href,hc,?_⟩
  intro V hV
  obtain ⟨T,hT,ht'⟩ := hback j V hV
  exact ⟨T,hT,ht'.trans ((sqF_triangle_sq _ Z _).trans
    (mul_le_mul_of_nonneg_left (add_le_add hz le_rfl) (by norm_num)))⟩

/-- The remaining reconstruction problem starts in dimension n on every
axis. All rank and error constraints refer to a single array Z j at once. -/
def ReferenceClaim (F : Type) [RCLike F] (n : ℕ) : Prop :=
  ∀ ρ : ℕ → ℝ, IsScale ρ → ∀ d : ℕ → ℕ, (∀ j, 2 ≤ d j) →
    Moderate ρ (fun j => (d j : ℝ)) →
    ∀ r : ℕ, 1 < r → r ≤ n → ∀ (a : ℕ) (ε : ℕ → ℝ), (∀ j, 0 ≤ ε j) → Small ρ ε →
    ∀ Z : (j : ℕ) → Arr F (fun _ : Fin (d j) => n),
      (∀ j, ReferenceCut r (Z j) (ρ j ^ a)) → (∀ j, Cutwise r (Z j) (ε j)) →
      ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (V : (j : ℕ) → Arr F (fun _ : Fin (d (φ j)) => n)),
        (∀ j, AllCuts n (V j)) ∧ Small (ρ ∘ φ) (fun j => sqF (Z (φ j) - V j))

theorem ReferenceClaim.gap (h : ReferenceClaim F n) : GapClaim F n := by
  intro ρ hρ x hd Y hy hx r hr hrn δ hδ hs ht hgap
  obtain ⟨a,ha⟩ := reference_cut hρ x hd Y hy hx hr hs ht hgap
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp ha
  let f : ℕ → ℕ := fun j => j₀ + j
  have hf : StrictMono f := fun _ _ hij => Nat.add_lt_add_left hij j₀
  choose Z href hc hback using fun j => hj₀ (f j) (Nat.le_add_right _ _)
  obtain ⟨φ,hφ,V,hV,hv⟩ := h (ρ ∘ f) (hρ.subseq hf) (fun j => (x (f j)).d)
    (fun j => (x (f j)).hd) (hd.subseq hf) r hr hrn a (fun j => δ (f j) * 4)
    (fun j => mul_nonneg (hδ _) (by norm_num))
    ((hs.mul_moderate (moderate_const hρ 4) hρ).subseq hf) Z href hc
  choose T hT he using fun j => hback (φ j) (V j) (hV j)
  have hq := (hρ.subseq hf).subseq hφ
  refine ⟨f ∘ φ,hf.comp hφ,T,hT,?_⟩
  apply ((((hs.subseq hf).subseq hφ).add hv hq).mul_moderate (moderate_const hq 2) hq).mono
  filter_upwards with j
  rw [abs_of_nonneg (sqF_nonneg _), mul_comm]
  exact (he j).trans (le_abs_self _)

theorem simultaneous_of_reference (hn : 1 ≤ n)
    (hr : ReferenceClaim ℝ n) (hc : ReferenceClaim ℂ n) :
    ∃ (N : ℕ) (K : ℝ), 1 ≤ N ∧ 0 < K ∧ FieldClaim ℝ n N K ∧ FieldClaim ℂ n N K :=
  (simultaneous_iff_gap hn).mpr ⟨hr.gap,hc.gap⟩

end SimApprox
end
end

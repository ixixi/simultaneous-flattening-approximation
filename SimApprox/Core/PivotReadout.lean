module

public import SimApprox.Core.SiteScale

/-! # Recovering the corrected pivot slices

The label of a raw local matrix determines its coordinate and its site.
The original interpolation coefficients come from the distinguished
pivot group. They are retained when replacing the generators by their
commuting corrections. The base coordinate is always the identity.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Finset Products

variable {J : Type} {d r t l n : ℕ} {G U : Finset (Fin d)}

/-- Labelling of all generators still available after exclusions.
Multiple labels for the identity and redundant pivots are permitted. -/
structure SiteLabels (A : J → Mat r) (site : J → Finset (Fin d))
    (label : ↥G → Fin n → J) (a₀ : Fin n) : Prop where
  base : ∀ i, A (label i a₀) = 1
  available : ∀ v, Disjoint (site v) Gᶜ →
    (site v = ∅ ∧ A v = 1) ∨ ∃ i : G, site v = {i.val} ∧ ∃ a, v = label i a

/-- Use the same coefficients that represent the raw slice in group b. -/
def pivotCoeffs (label : ↥G → Fin n → J) (c : Fin t → J → Fin l → ℂ)
    (b : Fin t) (i : G) (a : Fin n) := c b (label i a)

/-- The adjusted local slices as elements of the generated algebra. -/
def pivotSlice (T : Fin l → Mat r) (c : ↥G → Fin n → Fin l → ℂ) (a₀ : Fin n)
    (i : G) (a : Fin n) : Algebra.adjoin ℂ (Set.range T) :=
  ⟨primarySlice T (c i) a₀ a,primarySlice_mem T (c i) a₀ a⟩

theorem pivotSlice_base (T : Fin l → Mat r) (c : ↥G → Fin n → Fin l → ℂ) (a₀ : Fin n)
    (i : G) : pivotSlice T c a₀ i a₀ = 1 := Subtype.ext (primarySlice_base T (c i) a₀)

theorem SiteLetter.restrict {T : Fin l → Mat r}
    {M : (i : G) → Fin n → Algebra.adjoin ℂ (Set.range T)}
    {S : Finset (Fin d)} {Y : Mat r}
    (h : SiteLetter (m := fun _ => n) T M S Y) (hU : U ⊆ G) (hs : S ⊆ U) :
    SiteLetter (m := fun _ => n) T (fun i => M ⟨i.val,hU i.property⟩) S Y := by
  rcases h with h | ⟨i,rfl,a,ha⟩
  · exact Or.inl h
  exact Or.inr ⟨⟨i.val,hs (mem_singleton_self _)⟩,rfl,a,ha⟩

section Estimate
variable {A : J → Mat r} {site : J → Finset (Fin d)}
    {label : ↥G → Fin n → J} {a₀ : Fin n} {p : Fin t → Fin l → J}
    {c : Fin t → J → Fin l → ℂ} {C η : ℝ}
    (h : SpanGroups (generatorColumns A) site Gᶜ p c C η)
    (hl : SiteLabels A site label a₀)

include h hl

/-- Absolute error bound for interpolating one physical letter. -/
theorem pivotSlice_error (b : Fin t) (T : Fin l → Mat r) (i : G) (a : Fin n)
    (ha : Disjoint (site (label i a)) Gᶜ) (x y : Fin r) :
    ‖(pivotSlice T (pivotCoeffs label c b) a₀ i a).val x y - A (label i a) x y‖ ≤
      |η| + ∑ k, ‖A (p b k) x y - T k x y‖ * |C| := by
  by_cases hz : a = a₀
  · rw [hz,pivotSlice_base,hl.base]
    simp only [Subalgebra.coe_one,sub_self,norm_zero]
    exact add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ =>
      mul_nonneg (norm_nonneg _) (abs_nonneg _))
  rw [norm_sub_rev]
  let v := label i a
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ k, A (p b k) x y * c b v k) _).trans
    (add_le_add ((h.error b v ha (x,y)).trans (le_abs_self _)) ?_)
  simp only [pivotSlice,pivotCoeffs,primarySlice,ite_eq_right hz,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [mul_comm (c b (label i a) k),← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left ((h.coeff _ _ _).trans (le_abs_self _)) (norm_nonneg _)



/-- Correct every available pivot. Unavailable labels are never used. -/
theorem corrected_pivots (b : Fin t) (T : Fin l → Mat r) :
    ∃ Y : J → Mat r, ∀ v, Disjoint (site v) Gᶜ →
      SiteLetter (m := fun _ => n) T (pivotSlice T (pivotCoeffs label c b) a₀) (site v) (Y v) ∧
      ∀ x y, ‖Y v x y - A v x y‖ ≤ |η| + ∑ k, ‖A (p b k) x y - T k x y‖ * |C| := by
  classical
  let P := fun (v : J) (M : Mat r) => Disjoint (site v) Gᶜ →
    SiteLetter (m := fun _ => n) T (pivotSlice T (pivotCoeffs label c b) a₀) (site v) M ∧
    ∀ x y, ‖M x y - A v x y‖ ≤ |η| + ∑ k, ‖A (p b k) x y - T k x y‖ * |C|
  suffices hP : ∀ v, ∃ M, P v M by exact Classical.axiomOfChoice hP
  intro v
  unfold P
  by_cases hv : Disjoint (site v) Gᶜ
  · rcases hl.available v hv with ⟨hs,ha⟩ | ⟨i,hs,a,rfl⟩
    · refine ⟨1,fun _ => ⟨.inl ⟨hs,rfl⟩,fun x y => ?_⟩⟩
      rw [ha,sub_self,norm_zero]
      exact add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ =>
        mul_nonneg (norm_nonneg _) (abs_nonneg _))
    · exact ⟨_,fun _ => ⟨.inr ⟨i,hs,a,rfl⟩,pivotSlice_error h hl b T i a hv⟩⟩
  exact ⟨0,fun h => (hv h).elim⟩

end Estimate


/-- Repeated spans and generator correction imply (11) for any one
collection of disjoint groups. The raw local coefficients need no repair. -/
theorem hasWordReadout_pivots {d : ℕ → ℕ} {J : ℕ → Type} {ρ C η : ℕ → ℝ} (hρ : IsScale ρ)
    {G : (j : ℕ) → Finset (Fin (d j))} {A : (j : ℕ) → J j → Mat r}
    {site : (j : ℕ) → J j → Finset (Fin (d j))}
    {p : (j : ℕ) → Fin t → Fin l → J j} {c : (j : ℕ) → Fin t → J j → Fin l → ℂ}
    {label : (j : ℕ) → ↥(G j) → Fin n → J j} {a₀ : Fin n}
    (hC : Moderate ρ C) (hη : Small ρ η)
    (h : ∀ j, SpanGroups (generatorColumns (A j)) (site j) (G j)ᶜ (p j) (c j) (C j) (η j))
    (hl : ∀ j, SiteLabels (A j) (site j) (label j) a₀)
    (σ : Fin (r^2) ↪ Fin t) (b : Fin t) {T : ℕ → Fin l → Mat r}
    (hT : ∀ j i k, Commute (T j i) (T j k))
    (ht : ∀ a x y, Moderate ρ (fun j => ‖T j a x y‖))
    (hc : ∀ a x y, Small ρ (fun j => ‖A j (p j b a) x y - T j a x y‖))
    (D : (j : ℕ) → ↥(G j) → Algebra.adjoin ℂ (Set.range (T j)))
    (hU : ∀ j, letterSites (site j) (p j) σ ⊆ G j)
    (hD : Moderate ρ (fun j => matrixSqF (siteScale (T j) (hT j) (D j) (hU j)))) :
    let M := fun j => pivotSlice (T j) (pivotCoeffs (label j) (c j) b) a₀
    HasWordReadout ρ (fun j => siteBlock (m := fun _ => n) (T j) (hT j)
      (fun i a => M j i a * D j i) (hU j))
      (fun j => siteScale (T j) (hT j) (D j) (hU j)) T := by
  intro M
  choose Y hy using fun j => corrected_pivots (h j) (hl j) b (T j)
  refine hasWordReadout_of_spans (m := fun _ _ => n)
    (G := fun j => letterSites (site j) (p j) σ) hρ hC hη h σ b hT ht hc
    (fun j i => M j ⟨i.val,hU j i.property⟩)
    (fun j i => D j ⟨i.val,hU j i.property⟩) (fun _ _ => a₀)
    (fun j _ => pivotSlice_base _ _ _ _) hD Y ?_ ?_
  · intro j u i
    exact (hy j _ ((h j).available (σ u) i)).1.restrict (hU j)
      (site_subset_letterSites _ _ σ u i)
  intro u i x y
  have ha : Moderate ρ (fun j => |C j|) :=
    hC.mono hρ (Filter.Eventually.of_forall fun _ => by rw [abs_abs])
  have hb : Small ρ (fun j => |η j|) :=
    hη.mono (Filter.Eventually.of_forall fun _ => by rw [abs_abs])
  have hs := small_finite_sum hρ (f := fun j k => ‖A j (p j b k) x y - T j k x y‖ * |C j|)
    (fun k => (hc k x y).mul_moderate ha hρ)
  apply (hb.add hs hρ).mono
  refine Filter.Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  exact ((hy j _ ((h j).available (σ u) i)).2 x y).trans (le_abs_self _)

end SimApprox
end
end

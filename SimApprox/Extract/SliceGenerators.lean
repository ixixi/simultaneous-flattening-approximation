module

public import SimApprox.Extract.SliceSequence
public import SimApprox.Extract.Repeated

/-! # Repeated generators from a sequence of reference cuts

The list at each stage consists of a permanent identity and the
matrices from the nonexceptional sites. Its site labels remember when
the commutator estimate from the double slices applies. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {F : Type} [RCLike F] {n r : ℕ}

namespace SliceStage

variable {d : ℕ} {X : Arr F (fun _ : Fin d => n)} {a₀ : Fin n}
    {γ c R ε B τ : ℝ} (Y : SliceStage X r a₀ γ c R ε)

/-- The identity has no site, even when every site is exceptional. -/
abbrev Label := Option (↥Y.Eᶜ × Fin n)

def generator : Y.Label → Matrix (Fin r) (Fin r) F
  | none => 1
  | some p => Y.M p.1.val p.2

def site : Y.Label → Finset (Fin Y.Pᶜ.card)
  | none => ∅
  | some p => {p.1.val}

theorem site_card (v : Y.Label) : (Y.site v).card ≤ 1 := by
  cases v <;> simp [site]

theorem generator_bound (h : Y.EntryBounds B τ) (v : Y.Label) (x y : Fin r) :
    ‖Y.generator v x y‖ ≤ B := by
  cases v with
  | none =>
    apply le_trans _ h.1
    simp only [generator, Matrix.one_apply]
    split <;> simp
  | some p => exact h.2.2.1 _ (Finset.mem_compl.mp p.1.property) p.2 x y

theorem generator_commutator (h : Y.EntryBounds B τ) (v w : Y.Label)
    (hv : Disjoint (Y.site v) (Y.site w)) (x y : Fin r) :
    ‖(Y.generator v * Y.generator w - Y.generator w * Y.generator v) x y‖ ≤ τ := by
  cases v with
  | none => simpa [generator] using h.2.1
  | some p =>
    cases w with
    | none => simpa [generator] using h.2.1
    | some q =>
      have hpq : p.1.val ≠ q.1.val := by simpa [site] using hv
      exact h.2.2.2 _ (Finset.mem_compl.mp p.1.property)
        _ (Finset.mem_compl.mp q.1.property) hpq p.2 q.2 x y

end SliceStage

/-- The reference-cut hypotheses suffice for both parts of the repeated
spans lemma, with the total exception count and the approximation and
commutator bounds on one subsequence. -/
theorem reference_repeated_spans {d : ℕ → ℕ} {ρ η : ℕ → ℝ}
    (hρ : IsScale ρ) (hr : 0 < r) (a₀ : Fin n)
    (a : ℕ) (hη : ∀ j, 0 ≤ η j) (hs : Small ρ η)
    (X : (j : ℕ) → Arr F (fun _ : Fin (d j) => n))
    (href : ∀ j, ReferenceCut r (X j) (ρ j ^ a)) (hcut : ∀ j, Cutwise r (X j) (η j)) :
    let s := r ^ 2
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (c : ℝ) (_ : 0 < c) (R ε B τ : ℕ → ℝ)
      (Y : (j : ℕ) → SliceStage (X (φ j)) r a₀ (ρ (φ j) ^ a) c (R j) (ε j))
      (l : ℕ) (D : (j : ℕ) → Finset (Fin (Y j).Pᶜ.card))
      (p : (j : ℕ) → Fin (2*s) → Fin l → (Y j).Label)
      (coef : (j : ℕ) → Fin (2*s) → (Y j).Label → Fin l → F) (C ξ : ℕ → ℝ)
      (T : ℕ → Fin l → Matrix (Fin r) (Fin r) F),
      Moderate (ρ ∘ φ) R ∧ Small (ρ ∘ φ) ε ∧
      Moderate (ρ ∘ φ) B ∧ Small (ρ ∘ φ) τ ∧ (∀ j, (Y j).EntryBounds (B j) (τ j)) ∧
      1 ≤ l ∧ l ≤ s ∧ Moderate (ρ ∘ φ) C ∧ Small (ρ ∘ φ) ξ ∧
      (∀ j, (Y j).E ⊆ D j ∧ (D j).card ≤ 2 * (r-1) + 2*s^3 ∧
        SpanGroups (generatorColumns (Y j).generator) (Y j).site
          (D j) (p j) (coef j) (C j) (ξ j)) ∧
      (∃ b, ∀ j i, T j i = (Y j).generator (p j b i)) ∧
      (∀ a x y, Moderate (ρ ∘ φ) (fun j => ‖T j a x y‖)) ∧
      ∀ a b x y, Small (ρ ∘ φ) (fun j => ‖(T j a * T j b - T j b * T j a) x y‖) := by
  intro s
  obtain ⟨φ,hφ,c,hc,R,ε,B,τ,Y,hR,hε,hB,hτ,hY⟩ :=
    reference_slices hρ hr a₀ a hη hs X href hcut
  obtain ⟨ψ,hψ,l,D,p,coef,C,ξ,T,hl,hk,hC,hξ,hg,ht,hm,hcomm⟩ :=
    repeated_spans (I := fun j => Fin (Y j).Pᶜ.card) (J := fun j => (Y j).Label)
      hr (hρ.subseq hφ) (fun j => (Y j).generator) (fun j => (Y j).site)
      (fun j => (Y j).site_card) (fun _ => ⟨none, rfl, rfl⟩)
      (fun j => (Y j).E) hB (fun j => (Y j).generator_bound (hY j))
      hτ (fun j v w _ _ hv => (Y j).generator_commutator (hY j) v w hv)
  refine ⟨φ ∘ ψ,hφ.comp hψ,c,hc,R ∘ ψ,ε ∘ ψ,B ∘ ψ,τ ∘ ψ,fun j => Y (ψ j),
    l,D,p,coef,C,ξ,T,hR.subseq hψ,hε.subseq hψ,hB.subseq hψ,hτ.subseq hψ,
    fun j => hY (ψ j),hl,hk,hC,hξ,?_,ht,hm,hcomm⟩
  intro j
  obtain ⟨he,hcard,hspan⟩ := hg j
  exact ⟨he,hcard.trans (Nat.add_le_add_right (Y (ψ j)).cardE _),hspan⟩

end SimApprox
end
end

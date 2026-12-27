module

public import SimApprox.Extract.Interpolation

/-! # Approximate spans on disjoint groups of sites -/

@[expose] public section
noncomputable section
namespace SimApprox
open Filter Finset Matrix

variable {α F : Type} [NormedField F] {ρ M : ℕ → ℝ} {k t : ℕ}

structure SpanGroups {I J : Type} [DecidableEq I]
    (A : Matrix α J F) (site : J → Finset I) (D : Finset I)
    (p : Fin t → Fin k → J) (c : Fin t → J → Fin k → F) (B η : ℝ) : Prop where
  available : ∀ b i, Disjoint (site (p b i)) D
  separate : Pairwise fun a b => Disjoint (pivotSites site (p a)) (pivotSites site (p b))
  coeff : ∀ b v i, ‖c b v i‖ ≤ B
  error : ∀ b v, Disjoint (site v) D → ∀ x, ‖A x v - ∑ i, A x (p b i) * c b v i‖ ≤ η

variable {I J : ℕ → Type} [∀ j, DecidableEq (I j)]

theorem repeated_groups [Fintype α] (t : ℕ) (hρ : IsScale ρ)
    (A : (j : ℕ) → Matrix α (J j) F) (site : (j : ℕ) → J j → Finset (I j))
    (hs : ∀ j c, (site j c).card ≤ 1)
    (hid : ∀ j, ∃ u c, site j c = ∅ ∧ A j u c = 1)
    (E : (j : ℕ) → Finset (I j)) (hm : Moderate ρ M) (hM : ∀ j i v, ‖A j i v‖ ≤ M j) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (l : ℕ) (D : (j : ℕ) → Finset (I (φ j)))
      (p : (j : ℕ) → Fin t → Fin l → J (φ j))
      (c : (j : ℕ) → Fin t → J (φ j) → Fin l → F) (B η : ℕ → ℝ),
      1 ≤ l ∧ l ≤ Fintype.card α ∧ Moderate (ρ ∘ φ) B ∧ Small (ρ ∘ φ) η ∧
      ∀ j, E (φ j) ⊆ D j ∧ (D j).card ≤ (E (φ j)).card + t * (Fintype.card α)^2 ∧
        SpanGroups (A (φ j)) (site (φ j)) (D j) (p j) (c j) (B j) (η j) := by
  obtain ⟨φ,hφ,l,D,a,ε,hl,hk,hε,hd⟩ := repeated_pivots t hρ A site hs hid E
  have hq := hρ.subseq hφ
  have hi : Moderate (ρ ∘ φ) (fun j => (ρ (φ j) ^ a)⁻¹) :=
    Apart.moderate_inv (u := fun j => ρ (φ j) ^ a)
      ⟨a,Eventually.of_forall fun j => le_abs_self _⟩ hq
  choose f hf hdis using fun j => (hd j).2.2.1
  refine ⟨φ,hφ,l,D,fun j b => (f j b).2,
    fun j b => pivotCoeff (A (φ j)) (f j b).1 (f j b).2,_,_,hl,hk,
    (((moderate_const hq (Fintype.card (Equiv.Perm (Fin l)))).mul
      ((hm.subseq hφ).pow hq l) hq).mul hi hq),hε.mul_moderate hi hq,?_⟩
  intro j
  have ha := fun b => (pivotSites_disjoint _ _ _).mp (hf j b).2
  refine ⟨(hd j).1,(hd j).2.1,ha,hdis j,?_,?_⟩
  · exact fun b => pivotCoeff_bound (hM _) (pow_pos (hρ.pos _) a) (hf j b).1
  · exact fun b _ hv => pivotCoeff_error (hd j).2.2.2
      (pow_pos (hρ.pos _) a) (hf j b).1 (ha b) hv

end SimApprox
end
end

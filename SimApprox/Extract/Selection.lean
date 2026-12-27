module

public import SimApprox.Extract.Packing

/-! # Selecting repeated groups at a common rank

At a given size either sufficiently many disjoint pivots survive at
one power on a subsequence, or a bounded set of sites meets all large
minors. In the latter case the next stage starts at a smaller size.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Filter Finset

variable {α F : Type} [NormedField F] {I J : ℕ → Type}
  [∀ j, DecidableEq (I j)] {ρ : ℕ → ℝ}

def RepeatedPivots (A : (j : ℕ) → Matrix α (J j) F)
    (site : (j : ℕ) → J j → Finset (I j)) (E : (j : ℕ) → Finset (I j))
    (ρ : ℕ → ℝ) (k t : ℕ) : Prop :=
  ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (l : ℕ) (D : (j : ℕ) → Finset (I (φ j)))
    (a : ℕ) (ε : ℕ → ℝ), 1 ≤ l ∧ l ≤ k ∧ Small (ρ ∘ φ) ε ∧
    ∀ j, E (φ j) ⊆ D j ∧ (D j).card ≤ (E (φ j)).card + t * k^2 ∧
      PivotPacking (A (φ j)) (site (φ j)) (D j) l t (ρ (φ j) ^ a) ∧
      MinorBudget (A (φ j)) (site (φ j)) (D j) (l+1) (ε j)

theorem select_pivot_size (t k : ℕ) (hρ : IsScale ρ)
    (A : (j : ℕ) → Matrix α (J j) F) (site : (j : ℕ) → J j → Finset (I j))
    (hs : ∀ j c, (site j c).card ≤ 1)
    (hid : ∀ j, ∃ u c, site j c = ∅ ∧ A j u c = 1)
    (E : (j : ℕ) → Finset (I j)) (ε : ℕ → ℝ) (hε : Small ρ ε)
    (h : ∀ j, MinorBudget (A j) (site j) (E j) (k+1) (ε j)) :
    RepeatedPivots A site E ρ k t := by
  induction k generalizing ρ I J ε with
  | zero =>
    obtain ⟨j,hj,hj'⟩ := ((hε 1).and hρ.eventually_lt_one).exists
    obtain ⟨u,c,he,hc⟩ := hid j
    have hb := h j (fun _ => u) (fun _ => c) (fun _ => by simp [he])
    rw [Matrix.det_fin_one,Matrix.submatrix_apply,hc,norm_one] at hb
    rw [pow_one] at hj
    exact (hj'.not_ge (hb.trans ((le_abs_self _).trans hj))).elim
  | succ k ih =>
    by_cases hp : ∃ a : ℕ, ∃ᶠ j in atTop,
        PivotPacking (A j) (site j) (E j) (k+1) t (ρ j ^ a)
    · obtain ⟨a,ha⟩ := hp
      obtain ⟨φ,hφ,hp⟩ := extraction_of_frequently_atTop ha
      exact ⟨φ,hφ,k+1,fun j => E (φ j),a,ε ∘ φ,Nat.succ_pos _,le_rfl,hε.subseq hφ,
        fun j => ⟨Subset.rfl,Nat.le_add_right _ _,hp j,h _⟩⟩
    have hf : ∀ a : ℕ, ∃ᶠ j in atTop,
        ¬ PivotPacking (A j) (site j) (E j) (k+1) t (ρ j ^ a) := by
      intro a
      exact (not_frequently.mp (fun ha => hp ⟨a,ha⟩)).frequently
    obtain ⟨φ,hφ,hf⟩ := extraction_forall_of_frequently hf
    choose D he hd hm using fun j => pivot_cover (hs (φ j)) (hf j)
    have hq := hρ.subseq hφ
    have hsmall : Small (ρ ∘ φ) (fun j => ρ (φ j) ^ j) :=
      small_of_growing_power hq tendsto_id (Eventually.of_forall fun j =>
        (abs_of_pos (pow_pos (hρ.pos _) _)).le)
    obtain ⟨ψ,hψ,l,R,a,δ,hl,hk,hδ,hr⟩ :=
      ih (I := I ∘ φ) (J := J ∘ φ) hq (fun j => A (φ j)) (fun j => site (φ j))
        (fun j => hs _) (fun j => hid _) D _ hsmall hm
    refine ⟨φ ∘ ψ,hφ.comp hψ,l,R,a,δ,hl,Nat.le_succ_of_le hk,hδ,?_⟩
    intro j
    obtain ⟨he',hd',hp',hm'⟩ := hr j
    refine ⟨(he _).trans he',?_,hp',hm'⟩
    exact hd'.trans ((Nat.add_le_add_right (hd (ψ j)) _).trans (by
      simp only [Function.comp_apply]
      nlinarith [Nat.zero_le (t*k)]))

theorem repeated_pivots [Fintype α] (t : ℕ) (hρ : IsScale ρ)
    (A : (j : ℕ) → Matrix α (J j) F) (site : (j : ℕ) → J j → Finset (I j))
    (hs : ∀ j c, (site j c).card ≤ 1)
    (hid : ∀ j, ∃ u c, site j c = ∅ ∧ A j u c = 1)
    (E : (j : ℕ) → Finset (I j)) :
    RepeatedPivots A site E ρ (Fintype.card α) t :=
  select_pivot_size t _ hρ A site hs hid E _ (small_zero hρ)
    fun _ => minorBudget_above_rows _ _ _

end SimApprox
end
end

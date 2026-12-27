module

public import SimApprox.Scale.Bounds
public import SimApprox.Core.Minors

/-! # Disjoint families of pivot minors

Every column uses at most one physical site. A permanent column can
have empty support and can then be selected in every family.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Filter Finset

variable {ι α β F : Type} [DecidableEq ι] {k t : ℕ}

/-- A packing at the current stage avoids all previously discarded sites. -/
def SitePacking {X : Type} (support : X → Finset ι) (good : X → Prop)
    (E : Finset ι) (t : ℕ) : Prop :=
  ∃ f : Fin t → X, (∀ b, good (f b) ∧ Disjoint (support (f b)) E) ∧
    Pairwise fun a b => Disjoint (support (f a)) (support (f b))

theorem packing_or_cover {X : Type} (support : X → Finset ι) (good : X → Prop)
    (hs : ∀ x, (support x).card ≤ k) (E : Finset ι) (t : ℕ) :
    SitePacking support good E t ∨
    ∃ E' : Finset ι, E ⊆ E' ∧ E'.card ≤ E.card + t * k ∧
      ∀ x, Disjoint (support x) E' → ¬ good x := by
  classical
  induction t generalizing E with
  | zero =>
    exact .inl ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ t ih =>
    by_cases hg : ∃ x, good x ∧ Disjoint (support x) E
    · obtain ⟨x,hx,hE⟩ := hg
      rcases ih (E ∪ support x) with ⟨f,hf,hp⟩ | ⟨E',he,hc,hh⟩
      · left
        refine ⟨Fin.cons x f,?_,?_⟩
        · intro i
          cases i using Fin.cases with
          | zero => simpa using And.intro hx hE
          | succ i => simpa using And.intro (hf i).1 (disjoint_union_right.mp (hf i).2).1
        intro i j hij
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact (hij rfl).elim
        · rename_i j
          simpa using (disjoint_union_right.mp (hf j).2).2.symm
        · rename_i i
          simpa using (disjoint_union_right.mp (hf i).2).2
        · rename_i i j
          simpa using hp (show i ≠ j from fun h => hij (congrArg Fin.succ h))
      · right
        refine ⟨E',subset_union_left.trans he,?_,hh⟩
        rw [Nat.succ_mul]
        have := card_union_le E (support x)
        have := hs x
        omega
    right
    exact ⟨E,Subset.rfl,Nat.le_add_right _ _,fun x h hx => hg ⟨x,hx,h⟩⟩

def pivotSites (site : β → Finset ι) (c : Fin k → β) : Finset ι :=
  univ.biUnion (fun i => site (c i))

theorem pivotSites_card (site : β → Finset ι) (hs : ∀ v, (site v).card ≤ 1)
    (c : Fin k → β) : (pivotSites site c).card ≤ k := by
  exact card_biUnion_le.trans ((sum_le_sum (fun i _ => hs (c i))).trans_eq (by simp))

theorem pivotSites_disjoint (site : β → Finset ι) (c : Fin k → β) (E : Finset ι) :
    Disjoint (pivotSites site c) E ↔ ∀ i, Disjoint (site (c i)) E := by
  simp only [pivotSites, disjoint_biUnion_left,mem_univ,forall_const]

variable [NormedField F]

/-- Choose row and column indices independently for each group. -/
def PivotPacking (A : Matrix α β F) (site : β → Finset ι) (E : Finset ι)
    (k t : ℕ) (δ : ℝ) : Prop :=
  SitePacking (fun p : (Fin k → α) × (Fin k → β) => pivotSites site p.2)
    (fun p => δ ≤ ‖(A.submatrix p.1 p.2).det‖) E t

/-- A common upper bound on every available minor of the indicated size. -/
def MinorBudget (A : Matrix α β F) (site : β → Finset ι) (E : Finset ι)
    (k : ℕ) (ε : ℝ) : Prop :=
  ∀ (u : Fin k → α) (c : Fin k → β), (∀ i, Disjoint (site (c i)) E) →
    ‖(A.submatrix u c).det‖ ≤ ε

theorem pivot_cover {A : Matrix α β F} {site : β → Finset ι} (hs : ∀ v, (site v).card ≤ 1)
    {E : Finset ι} {δ : ℝ} (hf : ¬ PivotPacking A site E k t δ) :
    ∃ E' : Finset ι, E ⊆ E' ∧ E'.card ≤ E.card + t * k ∧ MinorBudget A site E' k δ := by
  obtain ⟨E',he,hc,h⟩ := (packing_or_cover
    (fun p : (Fin k → α) × (Fin k → β) => pivotSites site p.2)
    (fun p => δ ≤ ‖(A.submatrix p.1 p.2).det‖) (fun p => pivotSites_card site hs p.2)
    E t).resolve_left hf
  exact ⟨E',he,hc,fun u c hu =>
    (lt_of_not_ge (h (u,c) ((pivotSites_disjoint site c _).mpr hu))).le⟩

omit [DecidableEq ι] in
theorem minorBudget_above_rows [Fintype α] (A : Matrix α β F)
    (site : β → Finset ι) (E : Finset ι) :
    MinorBudget A site E (Fintype.card α + 1) 0 := by
  intro u c _
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt u (by simp)
  rw [Matrix.det_zero_of_row_eq hij (by ext; simp [he]),norm_zero]

end SimApprox
end
end

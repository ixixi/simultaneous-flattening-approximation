module

public import SimApprox.Core.ReadoutBounds

/-! # Word readout for the normalized site products

The repeated-span estimates refer to raw generators. After correcting the
pivots and the chosen generators, the same coefficients still give the word
functionals. A partition of the regular sites then gives the product model
for the two-sided readout theorem.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Finset
open scoped IsMulCommutative

variable {K α : Type} [NormedField K] {r d t l : ℕ}

section Partition

variable {m : Fin d → ℕ} {G U V : Finset (Fin d)}
    (T : α → Matrix (Fin r) (Fin r) K) (hT : ∀ i j, Commute (T i) (T j))
    (B : (i : G) → Fin (m i.val) → Algebra.adjoin K (Set.range T))

/-- Product on a designated subblock of the regular sites. -/
def siteBlock (hU : U ⊆ G) (a : Coord m U) : Matrix (Fin r) (Fin r) K :=
  (siteProduct T hT (fun i => B ⟨i.val,hU i.property⟩) a).val

theorem siteBlock_mem (hU : U ⊆ G) (a : Coord m U) :
    siteBlock T hT B hU a ∈ Algebra.adjoin K (Set.range T) :=
  (siteProduct T hT (fun i => B ⟨i.val,hU i.property⟩) a).property

theorem contract_siteBlock_mem (hU : U ⊆ G) (f : Coord m U → K) :
    contractMatrices f (siteBlock T hT B hU) ∈ Algebra.adjoin K (Set.range T) :=
  Subalgebra.sum_mem _ (fun a _ => Subalgebra.smul_mem _ (siteBlock_mem T hT B hU a) _)

/-- Split the product into the two unions of pivot groups and all remaining sites. -/
theorem siteProduct_three (hU : U ⊆ G) (hV : V ⊆ G) (hd : Disjoint U V) (a : FullIdx m) :
    (siteProduct T hT B (split_equiv m G a).1).val =
      siteBlock T hT B hU (split_equiv m U a).1 *
      siteBlock T hT B hV (split_equiv m V a).1 *
      siteBlock T hT B (show G \ (U ∪ V) ⊆ G from sdiff_subset)
        (split_equiv m (G \ (U ∪ V)) a).1 := by
  let _ := comm_adjoin T hT
  let g : Fin d → Algebra.adjoin K (Set.range T) :=
    fun i => if h : i ∈ G then B ⟨i,h⟩ (a i) else 1
  have hblock (W : Finset (Fin d)) (hW : W ⊆ G) :
      siteBlock T hT B hW (split_equiv m W a).1 = (∏ i ∈ W, g i).val := by
    rw [← prod_attach]
    apply congrArg Subtype.val
    apply prod_congr rfl
    intro i _
    rw [show g i.val = B ⟨i.val,hW i.property⟩ (a i.val) from dite_eq_left (hW i.property)]
    rfl
  change siteBlock T hT B (show G ⊆ G from Subset.rfl) (split_equiv m G a).1 = _
  rw [hblock,hblock,hblock,hblock,← Subalgebra.coe_mul,← Subalgebra.coe_mul,
    ← prod_union hd,← prod_union disjoint_sdiff,union_sdiff_of_subset (union_subset hU hV)]

end Partition


/-- Equation (11) for a union of selected physical groups. Each chosen
letter may use any fixed group b of the repeated-span construction as
its target. Both corrections are measured from the original generators. -/
theorem hasWordReadout_of_spans {ρ C η : ℕ → ℝ} (hρ : IsScale ρ)
    {d : ℕ → ℕ} {m : (j : ℕ) → Fin (d j) → ℕ} {G E : (j : ℕ) → Finset (Fin (d j))}
    {J : ℕ → Type} {A : (j : ℕ) → J j → Matrix (Fin r) (Fin r) K}
    {site : (j : ℕ) → J j → Finset (Fin (d j))} {p : (j : ℕ) → Fin t → Fin l → J j}
    {c : (j : ℕ) → Fin t → J j → Fin l → K}
    (hC : Moderate ρ C) (hη : Small ρ η)
    (h : ∀ j, SpanGroups (generatorColumns (A j)) (site j) (E j) (p j) (c j) (C j) (η j))
    (σ : Fin (r^2) ↪ Fin t) (b : Fin t)
    {T : ℕ → Fin l → Matrix (Fin r) (Fin r) K} (hT : ∀ j i k, Commute (T j i) (T j k))
    (ht : ∀ a x y, Moderate ρ (fun j => ‖T j a x y‖))
    (hc : ∀ a x y, Small ρ (fun j => ‖A j (p j b a) x y - T j a x y‖))
    (M : (j : ℕ) → (i : G j) → Fin (m j i.val) → Algebra.adjoin K (Set.range (T j)))
    (D : (j : ℕ) → (i : G j) → Algebra.adjoin K (Set.range (T j)))
    (z : (j : ℕ) → Coord (m j) (G j)) (hz : ∀ j i, M j i (z j i) = 1)
    (hD : Moderate ρ (fun j => matrixSqF (siteProduct (T j) (hT j) (fun i _ => D j i) (z j)).val))
    (Y : (j : ℕ) → J j → Matrix (Fin r) (Fin r) K)
    (hy : ∀ j u i, SiteLetter (T j) (M j) (site j (p j (σ u) i)) (Y j (p j (σ u) i)))
    (he : ∀ u i x y, Small ρ (fun j =>
        ‖Y j (p j (σ u) i) x y - A j (p j (σ u) i) x y‖)) :
    HasWordReadout ρ
      (fun j a => (siteProduct (T j) (hT j) (fun i x => M j i x * D j i) a).val)
      (fun j => (siteProduct (T j) (hT j) (fun i _ => D j i) (z j)).val) T := by
  have hread := fun j => (h j).readsGroups (T j) (hT j) (M j) (D j) (z j) σ
    (hz j) (Y j) (hy j)
  exact hasWordReadout_of_letters hρ hread (fun j u a => c j (σ u) (p j b a)) T hC
    (fun j u a i => (h j).coeff (σ u) (p j b a) i) hD
    (readLetter_estimate hρ hC hη h σ (fun j => p j b) (fun j => (h j).available b)
      (fun j u i => Y j (p j (σ u) i)) T ht he hc)


/-- The repeated-span certificate survives embedding the regular-site
indices into the ambient set of axes. -/
theorem SpanGroups.map_sites {I I' J : Type} [DecidableEq I] [DecidableEq I']
    {A : Matrix α J K} {site : J → Finset I} {E : Finset I}
    {p : Fin t → Fin l → J} {c : Fin t → J → Fin l → K} {C η : ℝ}
    (h : SpanGroups A site E p c C η) (e : I ↪ I') :
    SpanGroups A (fun v => (site v).map e) (E.map e) p c C η := by
  refine ⟨fun b i => (disjoint_map e).mpr (h.available b i),?_,h.coeff,
    fun b v hv => h.error b v ((disjoint_map e).mp hv)⟩
  intro b u hbu
  apply (pivotSites_disjoint _ _ _).mpr
  intro i
  apply Disjoint.symm
  apply (pivotSites_disjoint _ _ _).mpr
  intro j
  apply (disjoint_map e).mpr
  exact (pivotSites_disjoint _ _ _).mp
    (((pivotSites_disjoint _ _ _).mp (h.separate hbu) i).symm) j

/-- The two unions of groups can use the same embeddings at every stage
of a sequence, even if their physical sites vary. -/
theorem span_halves {I J β : ℕ → Type} [∀ j, DecidableEq (I j)]
    {A : (j : ℕ) → Matrix (β j) (J j) K} {site : (j : ℕ) → J j → Finset (I j)}
    {E : (j : ℕ) → Finset (I j)}
    {p : (j : ℕ) → Fin (2*t) → Fin l → J j}
    {c : (j : ℕ) → Fin (2*t) → J j → Fin l → K} {C η : ℕ → ℝ}
    (h : ∀ j, SpanGroups (A j) (site j) (E j) (p j) (c j) (C j) (η j))
    (hs : ∀ j v, (site j v).card ≤ 1) (hl : l ≤ t) :
    ∃ σ τ : Fin t ↪ Fin (2*t), ∀ j,
      Disjoint (letterSites (site j) (p j) σ) (letterSites (site j) (p j) τ) ∧
      Disjoint (letterSites (site j) (p j) σ) (E j) ∧
      Disjoint (letterSites (site j) (p j) τ) (E j) ∧
      (letterSites (site j) (p j) σ).card ≤ t^2 ∧
      (letterSites (site j) (p j) τ).card ≤ t^2 := by
  let σ : Fin t ↪ Fin (2*t) := ⟨fun i => ⟨i.val,by omega⟩,by
    intro i j he; exact Fin.ext (congrArg (@Fin.val (2*t)) he)⟩
  let τ : Fin t ↪ Fin (2*t) := ⟨fun i => ⟨t+i.val,by omega⟩,by
    intro i j he; exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩
  have he (i j : Fin t) : σ i ≠ τ j := by
    intro hij
    have hv : i.val = t+j.val := congrArg Fin.val hij
    omega
  have hh : t*l ≤ t^2 := by rw [sq]; exact Nat.mul_le_mul_left _ hl
  exact ⟨σ,τ,fun j => ⟨(h j).letterSites_disjoint σ τ he,(h j).letterSites_available σ,
    (h j).letterSites_available τ,(letterSites_card _ _ _ (hs j)).trans hh,
    (letterSites_card _ _ _ (hs j)).trans hh⟩⟩


section Model

variable [Fintype α] {ρ η : ℕ → ℝ} {d : ℕ → ℕ} {m : (j : ℕ) → Fin (d j) → ℕ}
    {P E G₁ G₂ : (j : ℕ) → Finset (Fin (d j))}
    {f : (j : ℕ) → Coord (m j) ((P j ∪ E j)ᶜ \ (G₁ j ∪ G₂ j)) → K}
    {T : ℕ → α → Matrix (Fin r) (Fin r) K}
    {C : (j : ℕ) → Matrix (Coord (m j) (E j)) (Fin r) K}
    {L : (j : ℕ) → Matrix (Coord (m j) (P j)) (Fin r) K}
    {D₁ D₂ : ℕ → Matrix (Fin r) (Fin r) K}
    {X : (j : ℕ) → Arr K (m j)}

/-- Specialize the uniform estimate to the site product of equation (10).
The residual contraction belongs to the algebra by construction. -/
theorem two_sided_site_readout (hρ : IsScale ρ) (hPE : ∀ j, Disjoint (P j) (E j))
    (h₁ : ∀ j, G₁ j ⊆ (P j ∪ E j)ᶜ) (h₂ : ∀ j, G₂ j ⊆ (P j ∪ E j)ᶜ)
    (hd : ∀ j, Disjoint (G₁ j) (G₂ j))
    (hT : ∀ j a b, Commute (T j a) (T j b))
    (B : (j : ℕ) → (i : ↥((P j ∪ E j)ᶜ)) → Fin (m j i.val) →
      Algebra.adjoin K (Set.range (T j)))
    (hD : ∀ j, D₂ j ∈ Algebra.adjoin K (Set.range (T j)))
    (hX : ∀ j a, X j a = dotProduct (C j (split_equiv (m j) (E j) a).1)
      ((siteProduct (T j) (hT j) (B j) (split_equiv (m j) (P j ∪ E j)ᶜ a).1).val.mulVec
          (L j (split_equiv (m j) (P j) a).1)))
    (hcut : ∀ j, Cutwise r (X j) (η j)) (hη : Small ρ η)
    (hf : ∀ j, ∑ k, ‖f j k‖ ^ 2 = 1)
    (hC : Moderate ρ (fun j => matrixSqF (C j))) (hL : Moderate ρ (fun j => matrixSqF (L j)))
    (hZm : Moderate ρ (fun j => matrixSqF (contractMatrices (f j)
      (siteBlock (T j) (hT j) (B j) sdiff_subset))))
    (hr₁ : HasWordReadout ρ (fun j => siteBlock (T j) (hT j) (B j) (h₁ j)) D₁ T)
    (hr₂ : HasWordReadout ρ (fun j => siteBlock (T j) (hT j) (B j) (h₂ j)) D₂ T) :
    ∃ δ, Small ρ δ ∧ ∀ j S, S ⊆ P j ∪ E j →
      ∃ A : Matrix (Coord (m j) S × Word α (r^2))
        (Coord (m j) ((P j ∪ E j) \ S) × Word α (r^2)) K, A.rank ≤ r ∧
        ∀ u v, ‖coreMatrix (T j) (C j * (D₁ j * D₂ j * contractMatrices (f j)
          (siteBlock (T j) (hT j) (B j) sdiff_subset))) (L j) S u v - A u v‖ ≤ δ j := by
  refine two_sided_readout (X := X) hρ hPE h₁ h₂ hd hT hD
    (fun j => contract_siteBlock_mem (T j) (hT j) (B j) sdiff_subset (f j))
    ?_ hcut hη hf hC hL hZm hr₁ hr₂
  intro j a
  rw [hX,siteProduct_three (T j) (hT j) (B j) (h₁ j) (h₂ j) (hd j)]

end Model

end SimApprox
end
end

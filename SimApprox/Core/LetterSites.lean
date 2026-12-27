module

public import SimApprox.Core.Letters

/-! # Disjoint pivot groups for word readout

A selected pivot either uses the permanent identity or changes the index
at a single site. Choices in different groups have disjoint supports, so
they can be made in a single physical coordinate.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Finset
open scoped IsMulCommutative

variable {I J α β F : Type} {d s t l r : ℕ} [NormedField F]

section Groups

variable [DecidableEq I]

/-- Sites assigned to the given subsequence of pivot groups. -/
def letterSites (site : J → Finset I) (p : Fin t → Fin l → J) (σ : Fin s → Fin t) :=
  univ.biUnion fun b => pivotSites site (p (σ b))

theorem letterSites_card (site : J → Finset I) (p : Fin t → Fin l → J)
    (σ : Fin s → Fin t) (h : ∀ v, (site v).card ≤ 1) :
    (letterSites site p σ).card ≤ s*l :=
  card_biUnion_le.trans ((sum_le_sum (fun b _ => pivotSites_card site h (p (σ b)))).trans_eq
    (by simp))

theorem site_subset_letterSites (site : J → Finset I) (p : Fin t → Fin l → J)
    (σ : Fin s → Fin t) (b : Fin s) (i : Fin l) :
    site (p (σ b) i) ⊆ letterSites site p σ := by
  intro x hx
  exact mem_biUnion.mpr ⟨b,mem_univ _,mem_biUnion.mpr ⟨i,mem_univ _,hx⟩⟩

variable {A : Matrix β J F} {site : J → Finset I} {E : Finset I}
    {p : Fin t → Fin l → J} {c : Fin t → J → Fin l → F} {C η : ℝ}

theorem SpanGroups.letterSites_disjoint (h : SpanGroups A site E p c C η)
    (σ τ : Fin s → Fin t) (hst : ∀ i j, σ i ≠ τ j) :
    Disjoint (letterSites site p σ) (letterSites site p τ) := by
  rw [letterSites,letterSites,disjoint_biUnion_left]
  intro i _
  rw [disjoint_biUnion_right]
  exact fun j _ => h.separate (hst i j)

theorem SpanGroups.letterSites_available (h : SpanGroups A site E p c C η)
    (σ : Fin s → Fin t) : Disjoint (letterSites site p σ) E := by
  rw [letterSites,disjoint_biUnion_left]
  exact fun b _ => (pivotSites_disjoint _ _ _).mpr (h.available (σ b))

/-- The first s and the last s groups are the two disjoint collections used for readout. -/
theorem SpanGroups.letterSites_halves
    {p : Fin (2*s) → Fin l → J} {c : Fin (2*s) → J → Fin l → F}
    (h : SpanGroups A site E p c C η) (hs : ∀ v, (site v).card ≤ 1) (hl : l ≤ s) :
    ∃ σ τ : Fin s ↪ Fin (2*s),
      Disjoint (letterSites site p σ) (letterSites site p τ) ∧
      Disjoint (letterSites site p σ) E ∧ Disjoint (letterSites site p τ) E ∧
      (letterSites site p σ).card ≤ s^2 ∧ (letterSites site p τ).card ≤ s^2 := by
  let σ : Fin s ↪ Fin (2*s) := ⟨fun i => ⟨i.val,by omega⟩,by
    intro i j he; exact Fin.ext (congrArg (@Fin.val (2*s)) he)⟩
  let τ : Fin s ↪ Fin (2*s) := ⟨fun i => ⟨s+i.val,by omega⟩,by
    intro i j he; exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩
  have he (i j : Fin s) : σ i ≠ τ j := by
    intro hij
    have hv : i.val = s+j.val := congrArg Fin.val hij
    omega
  have hh : s*l ≤ s^2 := by rw [sq]; exact Nat.mul_le_mul_left _ hl
  exact ⟨σ,τ,h.letterSites_disjoint σ τ he,h.letterSites_available σ,h.letterSites_available τ,
    (letterSites_card site p σ hs).trans hh,(letterSites_card site p τ hs).trans hh⟩

end Groups

private theorem combine_disjoint {R : Type} [CommMonoid R] [Fintype I]
    {γ : I → Type} (M : (i : I) → γ i → R) (z : ∀ i, γ i) (hz : ∀ i, M i (z i) = 1)
    (n : ℕ) (u : Fin n → (i : I) → γ i)
    (hd : ∀ b c, b ≠ c → ∀ i, u b i ≠ z i → u c i = z i) :
    ∃ a : (i : I) → γ i, ∏ i, M i (a i) = ∏ b, ∏ i, M i (u b i) := by
  classical
  have he (i : I) : ∃ x, M i x = ∏ b, M i (u b i) := by
    by_cases h : ∃ b, u b i ≠ z i
    · obtain ⟨b,hb⟩ := h
      exact ⟨u b i,(prod_eq_single_of_mem (f := fun b => M i (u b i)) b (mem_univ _)
        (fun c _ hne => by rw [hd b c hne.symm i hb,hz])).symm⟩
    push Not at h
    exact ⟨z i,by simp [h,hz]⟩
  choose a ha using he
  exact ⟨a,(prod_congr rfl fun i _ => ha i).trans prod_comm⟩


section Sites
variable {m : Fin d → ℕ} {G : Finset (Fin d)}
    (T : α → Matrix (Fin r) (Fin r) F) (hT : ∀ i j, Commute (T i) (T j))
    (M : (i : G) → Fin (m i.val) → Algebra.adjoin F (Set.range T))
    (D : (i : G) → Algebra.adjoin F (Set.range T)) (z : Coord m G)

/-- A pivot uses the identity, or a slice at one of the physical sites. -/
def SiteLetter (S : Finset (Fin d)) (Y : Matrix (Fin r) (Fin r) F) : Prop :=
  (S = ∅ ∧ Y = 1) ∨ ∃ i : G, S = {i.val} ∧ ∃ a, Y = (M i a).val

include hT in
private theorem pick_letter (hz : ∀ i, M i (z i) = 1)
    {S : Finset (Fin d)} {Y : Matrix (Fin r) (Fin r) F} (h : SiteLetter T M S Y) :
    ∃ u : Coord m G, (∀ i : G, u i ≠ z i → i.val ∈ S) ∧
      (siteProduct T hT M u).val = Y := by
  let _ := comm_adjoin T hT
  rcases h with ⟨_,rfl⟩ | ⟨i,rfl,a,rfl⟩
  · exact ⟨z,fun _ h => (h rfl).elim,by simp [siteProduct,hz]⟩
  let u : Coord m G := Function.update z i a
  have hn (j : G) (hji : j ≠ i) : u j = z j := Function.update_of_ne hji a z
  refine ⟨u,?_,?_⟩
  · intro j hj
    by_cases hji : j = i
    · simp [hji]
    exact (hj (hn j hji)).elim
  have he : siteProduct T hT M u = M i a := by
    unfold siteProduct
    rw [prod_eq_single_of_mem i (mem_univ _)
      (fun j _ hji => by rw [hn j hji,hz])]
    simp [u]
  rw [he]

/-- Products of one pivot from each of the first n groups are visible in
a single coordinate of the normalized array. -/
theorem readsGroups_of_sites (hz : ∀ i, M i (z i) = 1)
    (site : Fin s → Fin l → Finset (Fin d)) (Y : Fin s → Fin l → Matrix (Fin r) (Fin r) F)
    (hd : ∀ b c, b ≠ c → ∀ i j, Disjoint (site b i) (site c j))
    (hy : ∀ b i, SiteLetter T M (site b i) (Y b i)) :
    ReadsGroups (fun a => (siteProduct T hT (fun i x => M i x * D i) a).val)
      (siteProduct T hT (fun i _ => D i) z).val Y := by
  let _ := comm_adjoin T hT
  intro n hn v
  let b := Fin.castLE hn
  choose u hu hval using fun i : Fin n => pick_letter T hT M z hz (hy (b i) (v i))
  have hdis (i j : Fin n) (hij : i ≠ j) (k : G) (hki : u i k ≠ z k) : u j k = z k := by
    by_contra hkj
    have h := hd (b i) (b j) ((Fin.castLE_injective hn).ne hij) (v i) (v j)
    exact Finset.disjoint_left.mp h (hu i k hki) (hu j k hkj)
  obtain ⟨a,ha⟩ := combine_disjoint M z hz n u hdis
  let R := Algebra.adjoin F (Set.range T)
  have he : (∏ k, M k (a k)) =
      (List.ofFn fun i => siteProduct T hT M (u i)).prod := by
    rw [List.prod_ofFn]
    exact ha
  refine ⟨a,?_⟩
  have hprod : siteProduct T hT (fun i x => M i x * D i) a =
      siteProduct T hT (fun i _ => D i) z * (List.ofFn fun i => siteProduct T hT M (u i)).prod := by
    rw [← he]
    unfold siteProduct
    rw [prod_mul_distrib,mul_comm]
  dsimp only
  rw [hprod,Subalgebra.coe_mul]
  congr 1
  change R.val (List.ofFn fun i => siteProduct T hT M (u i)).prod = _
  rw [map_list_prod,List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  exact hval i

/-- Direct specialization to the disjoint groups selected by repeated spans. -/
theorem SpanGroups.readsGroups {A : Matrix β J F} {site : J → Finset (Fin d)}
    {E : Finset (Fin d)} {p : Fin t → Fin l → J} {c : Fin t → J → Fin l → F}
    {C η : ℝ} (h : SpanGroups A site E p c C η) (σ : Fin s ↪ Fin t)
    (hz : ∀ i, M i (z i) = 1) (Y : J → Matrix (Fin r) (Fin r) F)
    (hy : ∀ b i, SiteLetter T M (site (p (σ b) i)) (Y (p (σ b) i))) :
    ReadsGroups (fun a => (siteProduct T hT (fun i x => M i x * D i) a).val)
      (siteProduct T hT (fun i _ => D i) z).val (fun b i => Y (p (σ b) i)) := by
  refine readsGroups_of_sites T hT M D z hz (fun b i => site (p (σ b) i)) _ ?_ hy
  intro b e hne i j
  have hs := h.separate (σ.injective.ne hne)
  exact ((pivotSites_disjoint _ _ _).mp
    (((pivotSites_disjoint _ _ _).mp hs i).symm) j).symm

end Sites

end SimApprox
end
end

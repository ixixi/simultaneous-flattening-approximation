module

public import SimApprox.Supplement.Lower

/-! # The two separation conditions fail above rank two

The support consists of four fixed words and any number of fresh diagonal
words. For one representative from each nontrivial cut, the columns
distinguish all the words. Choosing one word per occupied row then gives
an identity minor with exactly as many rows as the support uses.
-/

@[expose] public section
noncomputable section
namespace SimApprox

/-- A single test must simultaneously split both pairs of distinct axes. -/
def SeparatesDisjointPairs {d t : ℕ} (tests : Fin t → Finset (Fin d)) : Prop :=
  ∀ a b c e : Fin d, a ≠ b → c ≠ e → a ≠ c → a ≠ e → b ≠ c → b ≠ e →
    ∃ j, (a ∈ tests j ↔ b ∉ tests j) ∧ (c ∈ tests j ↔ e ∉ tests j)

/-- A designated axis of dimension at least three must be separated
from any two other axes by the same test. -/
def SeparatesLargeAxes {d t : ℕ} (m : Fin d → ℕ) (tests : Fin t → Finset (Fin d)) : Prop :=
  ∀ a b c : Fin d, 3 ≤ m a → a ≠ b → a ≠ c → b ≠ c →
    ∃ j, (a ∈ tests j ↔ b ∉ tests j) ∧ (a ∈ tests j ↔ c ∉ tests j)

namespace FourAxis

/-- The four singletons, then 12 and 13, with axes numbered from zero. -/
def tests : Fin 6 → Finset (Fin 4) := ![{0},{1},{2},{3},{0,1},{0,2}]

theorem separates_pairs : SeparatesDisjointPairs tests := by
  unfold SeparatesDisjointPairs
  decide

theorem separates_axes (m : Fin 4 → ℕ) : SeparatesLargeAxes m tests := by
  have h : ∀ a b c : Fin 4, a ≠ b → a ≠ c →
      ∃ j, (a ∈ tests j ↔ b ∉ tests j) ∧ (a ∈ tests j ↔ c ∉ tests j) := by decide
  exact fun a b c _ hab hac _ => h a b c hab hac

def baseDims : Fin 4 → ℕ := ![2,2,2,3]

def baseWord : Fin 4 → Fin 4 → ℕ :=
  ![![0,0,0,0], ![0,0,1,1], ![0,1,0,2], ![1,1,1,0]]

theorem base_lt : ∀ w i, baseWord w i < baseDims i := by decide

def dims (t : ℕ) (i : Fin 4) : ℕ := baseDims i + t

/-- The fresh terms use distinct new coordinates on every axis. -/
def word (t : ℕ) : Fin 4 ⊕ Fin t → FullIdx (dims t)
  | .inl w => fun i => ⟨baseWord w i, (base_lt w i).trans_le (Nat.le_add_right _ _)⟩
  | .inr w => fun i => ⟨baseDims i + w.val, Nat.add_lt_add_left w.isLt _⟩

def tensor (K : Type) [Field K] (t : ℕ) : Arr K (dims t) := supportArray K (word t)

private theorem rank_representatives (K : Type) [Field K] {d : ℕ} {m : Fin d → ℕ}
    {W U : Type} [Fintype U] (a : W → FullIdx m) (S : Finset (Fin d)) (p : U → W)
    (hcover : ∀ w, ∃ u, (split_equiv m S (a (p u))).1 = (split_equiv m S (a w)).1)
    (hrows : Function.Injective fun u => (split_equiv m S (a (p u))).1)
    (hcols : Function.Injective fun w => (split_equiv m S (a w)).2) :
    (flat S (supportArray K a)).rank = Fintype.card U := by
  classical
  refine le_antisymm (rank_supportArray_le K a S _ hcover) ?_
  let row := fun u => (split_equiv m S (a (p u))).1
  let col := fun u => (split_equiv m S (a (p u))).2
  have hid : (flat S (supportArray K a)).submatrix row col = 1 := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, show flat S (supportArray K a) (row i) (col i) = _ from
        flat_apply_split S (supportArray K a) (a (p i))]
      exact ite_eq_left ⟨p i,rfl⟩
    rw [ite_eq_right hij]
    change supportArray K a ((split_equiv m S).symm (row i,col j)) = 0
    apply ite_eq_right
    rintro ⟨w,hw⟩
    have hp := (split_equiv m S).eq_symm_apply.mp hw
    have hcol := congrArg Prod.snd hp
    have hw' : w = p j := hcols hcol
    subst w
    have hrow := congrArg Prod.fst hp
    exact hij (hrows hrow.symm)
  have hle := (flat S (supportArray K a)).rank_submatrix_le row col
  rwa [hid, Matrix.rank_one] at hle

private theorem word_injective (t : ℕ) (S : Finset (Fin 4)) {k : ℕ} (p : Fin k → Fin 4)
    (hs : S.Nonempty)
    (hinj : ∀ u v, (∀ i ∈ S, baseWord (p u) i = baseWord (p v) i) → u = v) :
    Function.Injective fun u : Fin k ⊕ Fin t =>
      (split_equiv (dims t) S (word t (Sum.map p id u))).1 := by
  intro x y he
  have h (i) (hi : i ∈ S) : (word t (Sum.map p id x) i).val =
      (word t (Sum.map p id y) i).val := congrArg Fin.val (congrFun he ⟨i,hi⟩)
  obtain ⟨i,hi⟩ := hs
  rcases x with u|u <;> rcases y with v|v
  · exact congrArg Sum.inl (hinj u v h)
  · have hbad : baseWord (p u) i = baseDims i + v.val := h i hi
    exact ((base_lt (p u) i).not_ge (hbad.symm ▸ Nat.le_add_right _ v.val)).elim
  · have hbad : baseDims i + u.val = baseWord (p v) i := h i hi
    exact ((base_lt (p v) i).not_ge (hbad ▸ Nat.le_add_right _ u.val)).elim
  · have hval : baseDims i + u.val = baseDims i + v.val := h i hi
    exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel hval))

private theorem rank_from_table (K : Type) [Field K] (t : ℕ)
    (S : Finset (Fin 4)) {k : ℕ} (p : Fin k → Fin 4) (hs : S.Nonempty)
    (hc : Sᶜ.Nonempty)
    (hcover : ∀ w, ∃ u, ∀ i ∈ S, baseWord (p u) i = baseWord w i)
    (hrow : ∀ u v, (∀ i ∈ S, baseWord (p u) i = baseWord (p v) i) → u = v)
    (hcol : ∀ u v, (∀ i ∈ Sᶜ, baseWord u i = baseWord v i) → u = v) :
    (flat S (tensor K t)).rank = k + t := by
  let rep := Sum.map p (id : Fin t → Fin t)
  have hcov : ∀ w, ∃ u, (split_equiv (dims t) S (word t (rep u))).1 =
      (split_equiv (dims t) S (word t w)).1 := by
    rintro (w|w)
    · obtain ⟨u,hu⟩ := hcover w
      exact ⟨.inl u, funext fun i => Fin.ext (hu i.val i.property)⟩
    exact ⟨.inr w,rfl⟩
  have hinj := word_injective t Sᶜ id hc hcol
  have hid : Sum.map (id : Fin 4 → Fin 4) (id : Fin t → Fin t) = id := by
    funext u
    cases u <;> rfl
  rw [hid] at hinj
  simpa only [tensor, Fintype.card_sum, Fintype.card_fin] using
    rank_representatives K (word t) S rep hcov (word_injective t S p hs hrow) hinj

/-- The first three tests have rank 2+t, the next three rank 3+t.
The remaining bipartition has rank 4+t. -/
theorem ranks (K : Type) [Field K] (t : ℕ) :
    (∀ j : Fin 6, (flat (tests j) (tensor K t)).rank = (if j.val < 3 then 2 else 3) + t) ∧
      (flat {0,3} (tensor K t)).rank = 4 + t := by
  constructor
  · intro j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
    · apply rank_from_table K t {0} ![0,3] <;> decide
    · apply rank_from_table K t {1} ![0,2] <;> decide
    · apply rank_from_table K t {2} ![0,1] <;> decide
    · apply rank_from_table K t {3} ![0,1,2] <;> decide
    · apply rank_from_table K t {0,1} ![0,2,3] <;> decide
    · apply rank_from_table K t {0,2} ![0,1,3] <;> decide
  · apply rank_from_table K t {0,3} ![0,1,2,3] <;> decide

/-- Every support word contributes a product of coordinate vectors.
The last t summands have fresh directions on all four axes. -/
theorem tensor_eq_products (K : Type) [Field K] (t : ℕ) (x : FullIdx (dims t)) :
    tensor K t x =
      (∑ w : Fin 4, ∏ i, if x i = word t (.inl w) i then (1 : K) else 0) +
      (∑ w : Fin t, ∏ i, if x i = word t (.inr w) i then (1 : K) else 0) := by
  classical
  have hw : Function.Injective (word t) := by
    have h := word_injective t Finset.univ (id : Fin 4 → Fin 4) Finset.univ_nonempty
      (by decide)
    have hid : Sum.map (id : Fin 4 → Fin 4) (id : Fin t → Fin t) = id := by
      funext u
      cases u <;> rfl
    rw [hid] at h
    exact fun u v he => h (congrArg (fun a => (split_equiv (dims t) Finset.univ a).1) he)
  let term (w : Fin 4 ⊕ Fin t) := ∏ i, if x i = word t w i then (1 : K) else 0
  suffices tensor K t x = ∑ w, term w by rw [this, Fintype.sum_sum_type]
  simp only [term, Fintype.prod_ite_zero, Finset.prod_const_one, ← funext_iff]
  by_cases hx : x ∈ Set.range (word t)
  · obtain ⟨u,rfl⟩ := hx
    simp [tensor, supportArray, hw.eq_iff]
  · have hn (w) : x ≠ word t w := fun he => hx ⟨w,he.symm⟩
    simp [tensor, supportArray, hx, hn]

private theorem classify : ∀ S : Finset (Fin 4), S.Nonempty → Sᶜ.Nonempty →
    (∃ j, S = tests j ∨ Sᶜ = tests j) ∨ S = {0,3} ∨ Sᶜ = {0,3} := by decide

/-- The rank increases by exactly t on every nontrivial cut, including its reverse. -/
theorem rank_increment (K : Type) [Field K] (t : ℕ)
    (S : Finset (Fin 4)) (hs : S.Nonempty) (hc : Sᶜ.Nonempty) :
    (flat S (tensor K t)).rank = (flat S (tensor K 0)).rank + t := by
  rcases classify S hs hc with ⟨j,hj|hj⟩|hj|hj
  · rw [hj, (ranks K t).1, (ranks K 0).1, Nat.add_zero]
  · rw [← rank_flat_compl S, ← rank_flat_compl S (tensor K 0), hj,
      (ranks K t).1, (ranks K 0).1, Nat.add_zero]
  · rw [hj, (ranks K t).2, (ranks K 0).2, Nat.add_zero]
  · rw [← rank_flat_compl S, ← rank_flat_compl S (tensor K 0), hj,
      (ranks K t).2, (ranks K 0).2, Nat.add_zero]

end FourAxis

/-- For every n at least three, both separation conditions hold and all six
tested ranks are at most n, but the 14|23 cut has rank n+1. -/
theorem rank_two_counterexample (K : Type) [Field K] {n : ℕ} (hn : 3 ≤ n) :
    ∃ (m : Fin 4 → ℕ) (tests : Fin 6 → Finset (Fin 4)) (X : Arr K m),
      (∀ i, 2 ≤ m i) ∧ SeparatesDisjointPairs tests ∧ SeparatesLargeAxes m tests ∧
      (∀ j, (flat (tests j) X).rank ≤ n) ∧
      (flat {0,3} X).rank = n + 1 ∧ ¬ AllCuts n X := by
  obtain ⟨ht,hb⟩ := FourAxis.ranks K (n-3)
  have he : (flat {0,3} (FourAxis.tensor K (n-3))).rank = n + 1 := by rw [hb]; omega
  refine ⟨FourAxis.dims (n-3), FourAxis.tests, FourAxis.tensor K (n-3), ?_,
    FourAxis.separates_pairs, FourAxis.separates_axes _, ?_, he, ?_⟩
  · have h : ∀ i, 2 ≤ FourAxis.baseDims i := by decide
    exact fun i => (h i).trans (Nat.le_add_right _ _)
  · intro j
    rw [ht j]
    split <;> omega
  · intro h
    exact (Nat.not_succ_le_self n) (he.symm.trans_le (h {0,3}))

end SimApprox
end
end

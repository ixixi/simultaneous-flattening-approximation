module

public import SimApprox.Cut.Reindex
public import Mathlib.Data.Nat.Log

/-! # A necessary number of fixed flattening tests

If two axes have identical membership strings, put one Bell pair on
those axes and q more on disjoint pairs. The support is indexed by
q+1 bits. Every tested matrix has at most 2^q nonzero rows or columns,
but another flattening contains an identity matrix of size 2^(q+1).
-/

@[expose] public section
noncomputable section
namespace SimApprox
variable {d : ℕ} {m : Fin d → ℕ} {K : Type} [Field K]

/-- The indicator of a finite set of coordinates presented by a map. -/
def supportArray (K : Type) [Field K] {W : Type} (a : W → FullIdx m) : Arr K m := by
  classical
  exact fun x => if x ∈ Set.range a then 1 else 0

private theorem support_entry {W : Type} (a : W → FullIdx m) (S : Finset (Fin d))
    (u : Coord m S) (v : Coord m Sᶜ) [Decidable (∃ w, split_equiv m S (a w) = (u,v))] :
    flat S (supportArray K a) u v =
      if ∃ w, split_equiv m S (a w) = (u,v) then 1 else 0 := by
  classical
  change supportArray K a ((split_equiv m S).symm (u,v)) = _
  have he : (split_equiv m S).symm (u,v) ∈ Set.range a ↔
      ∃ w, split_equiv m S (a w) = (u,v) := by
    simp only [Set.mem_range, Equiv.eq_symm_apply]
  simp only [supportArray, he]

/-- Count the rows which can meet the support, allowing duplicate encodings. -/
theorem rank_supportArray_le (K : Type) [Field K] {W U : Type} [Fintype U]
    (a : W → FullIdx m) (S : Finset (Fin d)) (r : U → Coord m S)
    (h : ∀ w, ∃ u, r u = (split_equiv m S (a w)).1) :
    (flat S (supportArray K a)).rank ≤ Fintype.card U := by
  classical
  refine (Matrix.rank_le_card_of_support_subset _ (Finset.univ.image r) ?_).trans
    (Finset.card_image_le.trans_eq (Finset.card_univ))
  rw [Function.support_subset_iff']
  intro u hu
  funext v
  change flat S (supportArray K a) u v = 0
  rw [support_entry, ite_eq_right]
  rintro ⟨w,hw⟩
  obtain ⟨b,hb⟩ := h w
  exact hu (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,hb.trans (congrArg Prod.fst hw)⟩)

/-- If both restrictions determine the word, the corresponding minor is the identity. -/
theorem rank_supportArray_ge (K : Type) [Field K] {W : Type} [Fintype W]
    (a : W → FullIdx m) (S : Finset (Fin d))
    (hr : Function.Injective fun w => (split_equiv m S (a w)).1)
    (hc : Function.Injective fun w => (split_equiv m S (a w)).2) :
    Fintype.card W ≤ (flat S (supportArray K a)).rank := by
  classical
  let r := fun w => (split_equiv m S (a w)).1
  let c := fun w => (split_equiv m S (a w)).2
  have h : (flat S (supportArray K a)).submatrix r c = 1 := by
    ext i j
    rw [Matrix.submatrix_apply, support_entry, Matrix.one_apply]
    congr 1
    apply propext
    constructor
    · rintro ⟨w,hw⟩
      have hw₁ := congrArg Prod.fst hw
      have hw₂ := congrArg Prod.snd hw
      exact (hr hw₁).symm.trans (hc hw₂)
    · rintro rfl
      exact ⟨i,rfl⟩
  have hle := (flat S (supportArray K a)).rank_submatrix_le r c
  rwa [h,Matrix.rank_one] at hle

/-- The obstruction in the proof of Proposition S4.1, over any field. -/
theorem unseparated_bell_pairs (K : Type) [Field K] (hm : ∀ i, 2 ≤ m i)
    (q : ℕ) (hd : 2 * (q + 1) ≤ d) (u v : Fin d) (huv : u ≠ v) :
    ∃ X : Arr K m, (∀ S : Finset (Fin d), (u ∈ S ↔ v ∈ S) → (flat S X).rank ≤ 2^q) ∧
      ∃ S, 2^(q+1) ≤ (flat S X).rank := by
  classical
  let rest := ({u,v} : Finset (Fin d))ᶜ
  have hcard : Fintype.card (Bool × Fin q) ≤ Fintype.card ↥rest := by
    rw [Fintype.card_coe, show rest = ({u,v} : Finset (Fin d))ᶜ from rfl, Finset.card_compl]
    simp [huv]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let b : Bool × Fin q → Fin d := fun p => (e p).val
  have binj : Function.Injective b := fun _ _ h => e.injective (Subtype.ext h)
  have hb (p) : b p ≠ u ∧ b p ≠ v := by
    simpa [rest,b] using (e p).property
  let W := (Fin q → Fin 2) × Fin 2
  let a : W → FullIdx m := fun w i => Fin.castLE (hm i)
    (if i = u ∨ i = v then w.2
     else Function.extend b (fun p => w.1 p.2) (fun _ => 0) i)
  have first (w : W) (p) : a w (b p) = Fin.castLE (hm _) (w.1 p.2) := by
    simp only [a, ite_eq_right (not_or.mpr (hb p)), binj.extend_apply]
  have second (w : W) (i) (hi : i = u ∨ i = v) : a w i = Fin.castLE (hm _) w.2 := by
    simp only [a,ite_eq_left hi]
  let X := supportArray K a
  have small (S : Finset (Fin d)) (hu : u ∉ S) (hv : v ∉ S) :
      (flat S X).rank ≤ 2^q := by
    let r := fun w : Fin q → Fin 2 => (split_equiv m S (a (w,0))).1
    have hs : ∀ w : W, ∃ z, r z = (split_equiv m S (a w)).1 := by
      intro w
      refine ⟨w.1,?_⟩
      funext i
      have h : ¬ (i.val = u ∨ i.val = v) := by
        rintro (h|h)
        · exact hu (h ▸ i.property)
        · exact hv (h ▸ i.property)
      change a (w.1,0) i.val = a w i.val
      simp only [a,ite_eq_right h]
    simpa [Fintype.card_fun] using rank_supportArray_le K a S r hs
  refine ⟨X,?_,?_⟩
  · intro S h
    by_cases hu : u ∈ S
    · rw [← rank_flat_compl]
      exact small _ (by simpa using hu) (by simpa using h.mp hu)
    exact small S hu (mt h.mpr hu)
  let S := insert u (Finset.univ.image fun j : Fin q => b (true,j))
  have recover (T : Finset (Fin d)) (t : Bool) (i : Fin d) (hi : i ∈ T)
      (hi' : i = u ∨ i = v) (ht : ∀ j, b (t,j) ∈ T) :
      Function.Injective fun w => (split_equiv m T (a w)).1 := by
    intro w w' he
    have agree (k) (hk : k ∈ T) : a w k = a w' k := congrFun he ⟨k,hk⟩
    apply Prod.ext
    · funext j
      have eq := agree _ (ht j)
      rw [first,first] at eq
      exact Fin.castLE_injective _ eq
    · have eq := agree i hi
      rw [second w i hi',second w' i hi'] at eq
      exact Fin.castLE_injective _ eq
  have hr := recover S true u (by simp [S]) (.inl rfl) fun j =>
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have hv : v ∈ Sᶜ := by
    simp only [S,Finset.mem_compl,Finset.mem_insert,Finset.mem_image]
    rintro (h|⟨j,_,h⟩)
    · exact huv h.symm
    · exact (hb _).2 h
  have hc := recover Sᶜ false v hv (.inr rfl) (by
    intro j
    simp only [S,Finset.mem_compl,Finset.mem_insert,Finset.mem_image]
    rintro (h|⟨l,_,h⟩)
    · exact (hb _).1 h
    · exact Bool.noConfusion (congrArg Prod.fst (binj h)))
  refine ⟨S,?_⟩
  simpa [W, Fintype.card_fun, pow_succ] using rank_supportArray_ge K a S hr hc

/-- Proposition S4.1. A family of fixed exact tests must distinguish every axis. -/
theorem fixed_tests_lower (K : Type) [Field K] (hm : ∀ i, 2 ≤ m i)
    {n t : ℕ} (hn : 1 ≤ n) (hd : 2 * (Nat.log 2 n + 1) ≤ d)
    (tests : Fin t → Finset (Fin d))
    (force : ∀ X : Arr K m, (∀ j, (flat (tests j) X).rank ≤ n) → AllCuts n X) :
    Nat.clog 2 d ≤ t := by
  classical
  let code := fun (i : Fin d) (j : Fin t) => decide (i ∈ tests j)
  have inj : Function.Injective code := by
    intro u v h
    by_contra huv
    obtain ⟨X,hX,S,hS⟩ := unseparated_bell_pairs K hm _ hd u v huv
    have hall := force X (fun j => (hX (tests j) (by
      simpa [code] using congrFun h j)).trans (Nat.pow_log_le_self _ (by omega)))
    exact (Nat.lt_pow_succ_log_self (b := 2) (by decide) n).not_ge (hS.trans (hall S))
  apply Nat.clog_le_of_le_pow
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code inj

end SimApprox
end
end

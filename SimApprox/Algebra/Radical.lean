module

public import SimApprox.Algebra.Normalize
public import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn

/-! # The character kernels in the primary components

In the triangular basis every element of the generated algebra has
constant diagonal on each group. Restricting to the range of a primary
projection and killing its character therefore forces the whole diagonal
to vanish. This gives the nilpotence assertion following equation (7).
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {r : ℕ} {κ H : Type} {g : Fin r → H} {T : κ → Matrix (Fin r) (Fin r) ℂ}
  {lam : H → κ → ℂ} {P : H → Matrix (Fin r) (Fin r) ℂ}
  {X : Matrix (Fin r) (Fin r) ℂ}

/-- The diagonal product rule propagates the equality of grouped entries
from the generators to the entire complex algebra. -/
theorem primary_adjoin_triangular (ht : ∀ l, (T l).BlockTriangular id)
    (hd : ∀ l i, T l i i = lam (g i) l) (hx : X ∈ Algebra.adjoin ℂ (Set.range T)) :
    X.BlockTriangular id ∧ ∀ i j, g i = g j → X i i = X j j := by
  induction hx using Algebra.adjoin_induction with
  | mem A ha =>
    obtain ⟨l,rfl⟩ := ha
    exact ⟨ht l,fun i j hij => by rw [hd,hd,hij]⟩
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨Matrix.blockTriangular_one.smul z,fun _ _ _ => by simp⟩
  | add A B _ _ ha hb =>
    refine ⟨ha.1.add hb.1,fun i j hij => ?_⟩
    rw [Matrix.add_apply,Matrix.add_apply,ha.2 i j hij,hb.2 i j hij]
  | mul A B _ _ ha hb =>
    have hm (i : Fin r) : (A * B) i i = A i i * B i i :=
      congrFun (Matrix.BlockTriangular.diag_mul Function.injective_id ha.1 hb.1) i
    exact ⟨ha.1.mul hb.1,fun i j hij => by rw [hm,hm,ha.2 i j hij,hb.2 i j hij]⟩

/-- The character χₕ obtained by evaluation at a representative diagonal entry. -/
def primaryCharacter (hg : Function.Surjective g) (ht : ∀ l, (T l).BlockTriangular id)
    (hd : ∀ l i, T l i i = lam (g i) l) (h : H) :
    Algebra.adjoin ℂ (Set.range T) →ₐ[ℂ] ℂ where
  toFun A := A.val (hg h).choose (hg h).choose
  map_one' := Matrix.one_apply_eq _
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' A B := congrFun (Matrix.BlockTriangular.diag_mul Function.injective_id
    (primary_adjoin_triangular ht hd A.property).1
    (primary_adjoin_triangular ht hd B.property).1) (hg h).choose
  commutes' z := by
    change (algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) z) _ _ = z
    rw [Algebra.algebraMap_eq_smul_one,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]

theorem primaryCharacter_apply (hg : Function.Surjective g)
    (ht : ∀ l, (T l).BlockTriangular id) (hd : ∀ l i, T l i i = lam (g i) l)
    (h : H) (A : Algebra.adjoin ℂ (Set.range T)) (i : Fin r) (hi : g i = h) :
    primaryCharacter hg ht hd h A = A.val i i :=
  (primary_adjoin_triangular ht hd A.property).2 _ _ ((hg h).choose_spec.trans hi.symm)

theorem primaryCharacter_generator (hg : Function.Surjective g)
    (ht : ∀ l, (T l).BlockTriangular id) (hd : ∀ l i, T l i i = lam (g i) l)
    (h : H) (l : κ) :
    primaryCharacter hg ht hd h ⟨T l,Algebra.subset_adjoin ⟨l,rfl⟩⟩ = lam h l := by
  change T l (hg h).choose (hg h).choose = _
  rw [hd,(hg h).choose_spec]

/-- The subspace of the generated algebra supported on component h with
zero character there. The diagonal formulation also works before choosing
representatives. -/
def primaryRadical (T : κ → Matrix (Fin r) (Fin r) ℂ)
    (g : Fin r → H) (P : H → Matrix (Fin r) (Fin r) ℂ) (h : H) :
    Submodule ℂ (Matrix (Fin r) (Fin r) ℂ) where
  carrier := {A | A ∈ Algebra.adjoin ℂ (Set.range T) ∧ A * P h = A ∧
    ∀ i, g i = h → A i i = 0}
  zero_mem' := ⟨(Algebra.adjoin ℂ (Set.range T)).zero_mem,zero_mul _,fun _ _ => rfl⟩
  add_mem' := by
    rintro A B ⟨ha,hap,had⟩ ⟨hb,hbp,hbd⟩
    exact ⟨(Algebra.adjoin ℂ (Set.range T)).add_mem ha hb,
      by rw [Matrix.add_mul,hap,hbp],fun i hi => by rw [Matrix.add_apply,had i hi,hbd i hi,add_zero]⟩
  smul_mem' := by
    rintro z A ⟨ha,hap,had⟩
    exact ⟨(Algebra.adjoin ℂ (Set.range T)).smul_mem ha z,
      by rw [smul_mul_assoc,hap],fun i hi => by rw [Matrix.smul_apply,had i hi,smul_zero]⟩

/-- One representative suffices to check the diagonal condition. -/
theorem mem_primaryRadical_iff (ht : ∀ l, (T l).BlockTriangular id)
    (hd : ∀ l i, T l i i = lam (g i) l) {h : H} {i : Fin r} (hi : g i = h) :
    X ∈ primaryRadical T g P h ↔
      X ∈ Algebra.adjoin ℂ (Set.range T) ∧ X * P h = X ∧ X i i = 0 := by
  refine ⟨fun hx => ⟨hx.1,hx.2.1,hx.2.2 i hi⟩,?_⟩
  rintro ⟨hx,hp,h₀⟩
  exact ⟨hx,hp,fun j hj =>
    ((primary_adjoin_triangular ht hd hx).2 j i (hj.trans hi.symm)).trans h₀⟩

variable [Fintype H] [DecidableEq H]

/-- The subspace is exactly ker(χₕ) intersected with the projected algebra. -/
theorem IsPrimarySystem.radical_iff (hs : IsPrimarySystem g T lam P)
    (hg : Function.Surjective g) (ht : ∀ l, (T l).BlockTriangular id)
    (hd : ∀ l i, T l i i = lam (g i) l) (h : H) (A : Algebra.adjoin ℂ (Set.range T)) :
    A.val ∈ primaryRadical T g P h ↔ primaryCharacter hg ht hd h A = 0 ∧
      ∃ Y ∈ Algebra.adjoin ℂ (Set.range T), Y * P h = A.val := by
  rw [mem_primaryRadical_iff ht hd (hg h).choose_spec,
    primaryCharacter_apply hg ht hd h A _ (hg h).choose_spec]
  constructor
  · rintro ⟨ha,hp,h₀⟩
    exact ⟨h₀,A.val,ha,hp⟩
  rintro ⟨h₀,Y,_,hy⟩
  have hi := hs.2.2.2.2.1 h
  refine ⟨A.property,?_,h₀⟩
  rw [← hy,Matrix.mul_assoc,hi.eq]

/-- Support removes the other groups' diagonal entries. -/
theorem IsPrimarySystem.radical_strict (hs : IsPrimarySystem g T lam P)
    (ht : ∀ l, (T l).BlockTriangular id) (hd : ∀ l i, T l i i = lam (g i) l)
    {h : H} (hx : X ∈ primaryRadical T g P h) : X.StrictBlockTriangular id := by
  obtain ⟨ha,hp,h₀⟩ := hx
  have hu := (primary_adjoin_triangular ht hd ha).1
  intro i j hij
  rcases (show j ≤ i from hij).eq_or_lt with he|he
  · subst j
    by_cases hi : g i = h
    · exact h₀ i hi
    have hm : (X * P h) i i = X i i * P h i i :=
      congrFun (Matrix.BlockTriangular.diag_mul Function.injective_id hu (hs.2.1 h)) i
    rw [hp,hs.2.2.1 h i,ite_eq_right hi,mul_zero] at hm
    exact hm
  exact hu he

theorem IsPrimarySystem.strict_of_supported (hs : IsPrimarySystem g T lam P)
    (ht : ∀ l, (T l).BlockTriangular id) (hd : ∀ l i, T l i i = lam (g i) l)
    {h : H} {i : Fin r} (hi : g i = h) (ha : X ∈ Algebra.adjoin ℂ (Set.range T))
    (hp : X * P h = X) (h₀ : X i i = 0) : X.StrictBlockTriangular id :=
  hs.radical_strict ht hd ((mem_primaryRadical_iff ht hd hi).mpr ⟨ha,hp,h₀⟩)

/-- A product of at least r elements vanishes even when the component
label is allowed to vary along the list. -/
theorem IsPrimarySystem.radical_prod_zero (hs : IsPrimarySystem g T lam P)
    (ht : ∀ l, (T l).BlockTriangular id) (hd : ∀ l i, T l i i = lam (g i) l)
    (L : List (Matrix (Fin r) (Fin r) ℂ)) (hL : ∀ A ∈ L, ∃ h, A ∈ primaryRadical T g P h)
    (hl : r ≤ L.length) : L.prod = 0 := by
  apply strict_list_prod_zero _ _ hl
  intro A hA
  obtain ⟨h,hh⟩ := hL A hA
  exact hs.radical_strict ht hd hh

theorem IsPrimarySystem.radical_nilpotent (hs : IsPrimarySystem g T lam P)
    (ht : ∀ l, (T l).BlockTriangular id) (hd : ∀ l i, T l i i = lam (g i) l)
    (h : H) (Z : Fin r → Matrix (Fin r) (Fin r) ℂ)
    (hz : ∀ i, Z i ∈ primaryRadical T g P h) :
    (List.ofFn Z).prod = 0 := by
  apply hs.radical_prod_zero ht hd _ _ (by simp)
  intro A hA
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
  exact ⟨h,hz i⟩

/-- In the submodule algebra the r-th power of the character kernel in
each primary component is the zero subspace. -/
theorem IsPrimarySystem.radical_pow_eq_bot (hs : IsPrimarySystem g T lam P)
    (ht : ∀ l, (T l).BlockTriangular id) (hd : ∀ l i, T l i i = lam (g i) l)
    (h : H) : (primaryRadical T g P h) ^ r = ⊥ := by
  apply bot_unique
  rw [Submodule.pow_eq_span_pow_set,Submodule.span_le]
  intro A ha
  obtain ⟨f,rfl⟩ := Set.mem_pow.mp ha
  exact
    (hs.radical_nilpotent ht hd h (fun i => (f i).val) fun i => (f i).property)

/-- Left and right multiplication by elements of the generated algebra
preserve the component kernel. -/
theorem IsPrimarySystem.radical_mul (hs : IsPrimarySystem g T lam P)
    (ht : ∀ l, (T l).BlockTriangular id) (hd : ∀ l i, T l i i = lam (g i) l)
    {h : H} (hx : X ∈ primaryRadical T g P h)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hy : Y ∈ Algebra.adjoin ℂ (Set.range T)) :
    Y * X ∈ primaryRadical T g P h ∧ X * Y ∈ primaryRadical T g P h := by
  obtain ⟨ha,hp,h₀⟩ := hx
  have hu := (primary_adjoin_triangular ht hd ha).1
  have hv := (primary_adjoin_triangular ht hd hy).1
  have hc : Commute (P h) Y := by
    apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy
    rintro _ ⟨l,rfl⟩
    exact hs.2.2.2.2.2.2.2.1 h l
  let S := Algebra.adjoin ℂ (Set.range T)
  refine ⟨⟨S.mul_mem hy ha,by rw [Matrix.mul_assoc,hp],?_⟩,
    ⟨S.mul_mem ha hy,by rw [Matrix.mul_assoc,← hc.eq,← Matrix.mul_assoc,hp],?_⟩⟩
  · intro i hi
    have hm : (Y * X) i i = Y i i * X i i :=
      congrFun (Matrix.BlockTriangular.diag_mul Function.injective_id hv hu) i
    rw [hm,h₀ i hi,mul_zero]
  intro i hi
  have hm : (X * Y) i i = X i i * Y i i :=
    congrFun (Matrix.BlockTriangular.diag_mul Function.injective_id hu hv) i
  rw [hm,h₀ i hi,zero_mul]

section Slices
variable {α : Type} [Fintype κ] [DecidableEq α]

omit [Fintype H] [DecidableEq H] in
theorem primaryCharacter_slice (hg : Function.Surjective g)
    (ht : ∀ l, (T l).BlockTriangular id) (hd : ∀ l i, T l i i = lam (g i) l)
    (c : α → κ → ℂ) (a₀ a : α) (h : H) :
    primaryCharacter hg ht hd h
      ⟨primarySlice T c a₀ a,primarySlice_mem T c a₀ a⟩ = primaryEval lam c a₀ h a := by
  change primarySlice T c a₀ a (hg h).choose (hg h).choose = _
  rw [primaryEval_diag T lam c a₀ g hd,(hg h).choose_spec]

/-- The centered matrix in (7) gives an element of the component kernel. -/
theorem IsPrimarySystem.primaryN_mem_radical [Fintype α] (hs : IsPrimarySystem g T lam P)
    (ht : ∀ l, (T l).BlockTriangular id) (hd : ∀ l i, T l i i = lam (g i) l)
    (c : α → κ → ℂ) (a₀ a : α) (h : H) :
    primaryN P (primaryEval lam c a₀) (primarySlice T c a₀) a h ∈ primaryRadical T g P h := by
  obtain ⟨hn,hp⟩ := hs.centered ht hd c a₀ a h
  exact ⟨primaryN_mem hs.1 _ (primarySlice_mem T c a₀) a h,hp,fun i _ => hn (le_refl i)⟩

end Slices

end SimApprox
end
end

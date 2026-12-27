module

public import SimApprox.Algebra.Primary

/-! # Separating distinct diagonal characters

For each ordered pair of different groups, use a coordinate on which the
characters differ. Each normalized factor has value one on the target
group and zero on the other group. Multiplication over all other groups
gives the indicator before applying the common primary polynomial.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Polynomial

variable {r : ℕ} {H κ : Type}

/-- The separating coordinate can be chosen to maximize the gap. This
also covers an empty set of generators when only one character occurs. -/
theorem exists_max_separating_index [Fintype κ] (lam : H → κ → ℂ)
    (hlam : Function.Injective lam) :
    ∃ sel : (h : H) → {j : H // h ≠ j} → κ,
      (∀ h j, lam h (sel h j) ≠ lam j.val (sel h j)) ∧
        ∀ h j a, ‖lam h a - lam j.val a‖ ≤ ‖lam h (sel h j) - lam j.val (sel h j)‖ := by
  have hex (h : H) (j : {j : H // h ≠ j}) :
      ∃ b, lam h b ≠ lam j.val b ∧
        ∀ a, ‖lam h a - lam j.val a‖ ≤ ‖lam h b - lam j.val b‖ := by
    obtain ⟨a,ha⟩ := Function.ne_iff.mp (hlam.ne j.property)
    obtain ⟨b,_,hb⟩ := Finset.univ.exists_max_image (fun b => ‖lam h b - lam j.val b‖)
      ⟨a,Finset.mem_univ _⟩
    refine ⟨b,?_,fun x => hb x (Finset.mem_univ _)⟩
    exact sub_ne_zero.mp (norm_pos_iff.mp
      ((norm_pos_iff.mpr (sub_ne_zero.mpr ha)).trans_le (hb a (Finset.mem_univ _))))
  choose sel hsel hmax using hex
  exact ⟨sel,hsel,hmax⟩

/-- One normalized factor in the separator. -/
def primaryFactor (T : κ → Matrix (Fin r) (Fin r) ℂ) (lam : H → κ → ℂ)
    (sel : (h : H) → {j : H // h ≠ j} → κ) (h : H) (j : {j : H // h ≠ j}) :
    Matrix (Fin r) (Fin r) ℂ :=
  (lam h (sel h j) - lam j.val (sel h j))⁻¹ •
    (T (sel h j) - lam j.val (sel h j) • 1)

variable [Fintype H] [DecidableEq H]

/-- Products are taken in a fixed list order on the other groups. -/
def primarySeparator (T : κ → Matrix (Fin r) (Fin r) ℂ) (lam : H → κ → ℂ)
    (sel : (h : H) → {j : H // h ≠ j} → κ) (h : H) : Matrix (Fin r) (Fin r) ℂ :=
  (Finset.univ.toList.map (primaryFactor T lam sel h)).prod

private theorem triangular_list_prod (L : List (Matrix (Fin r) (Fin r) ℂ))
    (ht : ∀ A ∈ L, A.BlockTriangular id) :
    L.prod.BlockTriangular id ∧ ∀ i, L.prod i i = (L.map fun A => A i i).prod := by
  induction L with
  | nil => exact ⟨Matrix.blockTriangular_one, fun _ => Matrix.one_apply_eq _⟩
  | cons A L ih =>
    have ha := ht A (List.mem_cons_self ..)
    obtain ⟨hu,hd⟩ := ih (fun B hB => ht B (.tail _ hB))
    rw [List.prod_cons]
    refine ⟨ha.mul hu,fun i => ?_⟩
    have he : (A * L.prod) i i = A i i * L.prod i i :=
      congrFun (Matrix.BlockTriangular.diag_mul Function.injective_id ha hu) i
    rw [he, hd, List.map_cons, List.prod_cons]

/-- The separator belongs to the generated algebra for any selected coordinates. -/
theorem primarySeparator_mem (T : κ → Matrix (Fin r) (Fin r) ℂ) (lam : H → κ → ℂ)
    (sel : (h : H) → {j : H // h ≠ j} → κ) (h : H) :
    primarySeparator T lam sel h ∈ Algebra.adjoin ℂ (Set.range T) := by
  let S := Algebra.adjoin ℂ (Set.range T)
  apply S.list_prod_mem
  intro A hA
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
  have ht : T (sel h j) ∈ S := Algebra.subset_adjoin ⟨_,rfl⟩
  exact S.smul_mem (S.sub_mem ht (S.smul_mem S.one_mem _)) _

/-- Real polynomial evaluation stays in every complex subalgebra containing A. -/
theorem primary_aeval_mem (S : Subalgebra ℂ (Matrix (Fin r) (Fin r) ℂ))
    {A : Matrix (Fin r) (Fin r) ℂ} (ha : A ∈ S) (p : ℝ[X]) : aeval A p ∈ S := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply ℝ ℂ _]
    exact S.algebraMap_mem _
  | add p q hp hq =>
    rw [map_add]
    exact S.add_mem hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact S.mul_mem ih ha

/-- The indicator diagonals and commutation needed for the primary polynomial. -/
theorem primarySeparator_spec (g : Fin r → H)
    (T : κ → Matrix (Fin r) (Fin r) ℂ) (lam : H → κ → ℂ)
    (sel : (h : H) → {j : H // h ≠ j} → κ)
    (hsel : ∀ h j, lam h (sel h j) ≠ lam j.val (sel h j))
    (hT : ∀ a, (T a).BlockTriangular id) (hL : ∀ a i, T a i i = lam (g i) a)
    (hTT : ∀ a b, Commute (T a) (T b)) :
    let Q := primarySeparator T lam sel
    (∀ h, (Q h).BlockTriangular id) ∧
    (∀ h i, Q h i i = if g i = h then 1 else 0) ∧
    (∀ h j, Commute (Q h) (Q j)) ∧ (∀ h a, Commute (Q h) (T a)) := by
  let Q := primarySeparator T lam sel
  let L (h : H) := Finset.univ.toList.map (primaryFactor T lam sel h)
  have ht (h) : ∀ A ∈ L h, A.BlockTriangular id := by
    intro A hA
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
    exact ((hT _).sub (Matrix.blockTriangular_one.smul _)).smul _
  have hc (h) (B : Matrix (Fin r) (Fin r) ℂ) (hB : ∀ a, Commute (T a) B) :
      Commute (Q h) B := by
    apply Commute.list_prod_left
    intro A hA
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
    exact ((hB _).sub_left ((Commute.one_left B).smul_left _)).smul_left _
  have hqt (h a) : Commute (Q h) (T a) := hc h _ (fun b => hTT b a)
  refine ⟨fun h => (triangular_list_prod _ (ht h)).1, ?_,
    fun h j => hc h _ (fun a => (hqt j a).symm), hqt⟩
  intro h i
  change (L h).prod i i = _
  rw [(triangular_list_prod _ (ht h)).2]
  have hd (j) : primaryFactor T lam sel h j i i =
      (lam h (sel h j) - lam j.val (sel h j))⁻¹ *
      (lam (g i) (sel h j) - lam j.val (sel h j)) := by
    simp only [primaryFactor, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, hL]
  split
  · next he =>
    apply List.prod_eq_one
    intro z hz
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
    rw [hd,he,inv_mul_cancel₀ (sub_ne_zero.mpr (hsel h j))]
  · next he =>
    let j : {j : H // h ≠ j} := ⟨g i,Ne.symm he⟩
    apply List.prod_eq_zero
    refine List.mem_map.mpr ⟨primaryFactor T lam sel h j, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨j,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩
    rw [hd]
    simp only [j,sub_self,mul_zero]

/-- The primary identities together with membership in the generated algebra. -/
def IsPrimarySystem (g : Fin r → H)
    (T : κ → Matrix (Fin r) (Fin r) ℂ) (lam : H → κ → ℂ)
    (P : H → Matrix (Fin r) (Fin r) ℂ) : Prop :=
  (∀ h, P h ∈ Algebra.adjoin ℂ (Set.range T)) ∧
  (∀ h, (P h).BlockTriangular id) ∧
  (∀ h i, P h i i = if g i = h then 1 else 0) ∧
  (∀ h, P h ≠ 0) ∧ (∀ h, IsIdempotentElem (P h)) ∧
  (∀ h j, P h * P j = if h = j then P h else 0) ∧
  (∑ h, P h) = 1 ∧ (∀ h a, Commute (P h) (T a)) ∧
  ∀ h (l : Fin r → κ), (List.ofFn fun i => T (l i) - lam h (l i) • 1).prod * P h = 0

/-- Use any common interpolation polynomial and any separating coordinates.
This version lets the same polynomial be used throughout a sequence. -/
theorem separated_primary_components (hr : 0 < r) {p : ℝ[X]} (hp : X ^ r ∣ p)
    (hq : (X - 1) ^ r ∣ 1 - p) (g : Fin r → H) (hg : Function.Surjective g)
    (T : κ → Matrix (Fin r) (Fin r) ℂ) (lam : H → κ → ℂ)
    (sel : (h : H) → {j : H // h ≠ j} → κ)
    (hsel : ∀ h j, lam h (sel h j) ≠ lam j.val (sel h j))
    (hT : ∀ a, (T a).BlockTriangular id) (hL : ∀ a i, T a i i = lam (g i) a)
    (hTT : ∀ a b, Commute (T a) (T b)) :
    IsPrimarySystem g T lam (fun h => aeval (primarySeparator T lam sel h) p) := by
  obtain ⟨hQ,hD,hQQ,hQT⟩ := primarySeparator_spec g T lam sel hsel hT hL hTT
  exact ⟨fun h => primary_aeval_mem _ (primarySeparator_mem T lam sel h) p,
    primary_components hr hp hq g hg _ T lam hQ hT hD hL hQQ hQT⟩

/-- Distinct joint diagonal characters of triangular commuting matrices
give a full set of nonzero complementary primary projections. -/
theorem exists_primary_components (hr : 0 < r) (g : Fin r → H) (hg : Function.Surjective g)
    (T : κ → Matrix (Fin r) (Fin r) ℂ) (lam : H → κ → ℂ) (hlam : Function.Injective lam)
    (hT : ∀ a, (T a).BlockTriangular id) (hL : ∀ a i, T a i i = lam (g i) a)
    (hTT : ∀ a b, Commute (T a) (T b)) :
    ∃ P, IsPrimarySystem g T lam P := by
  obtain ⟨p,hp,hq⟩ := primary_polynomial r
  choose sel hsel using fun (h : H) (j : {j : H // h ≠ j}) =>
    Function.ne_iff.mp (hlam.ne j.property)
  exact ⟨_,separated_primary_components hr hp hq g hg T lam sel hsel hT hL hTT⟩

end SimApprox
end
end

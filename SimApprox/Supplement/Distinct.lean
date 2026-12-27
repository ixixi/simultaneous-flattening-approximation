module

public import SimApprox.Entropy.Regroup

/-! # Counting physical tests once

Keep the marked list for the counting argument. To measure the maximum
error, orient each split toward one fixed axis, merge repetitions, and
discard the trivial split. The resulting list works for all dimensions,
fields and positive target ranks simultaneously.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Finset Real

variable {d m k n b N : ℕ} {F : Type} [RCLike F] {a : Fin d → ℕ}

/-- No trivial cut, duplicate or complementary pair of positions. -/
def DistinctTests (C : Fin k → Finset (Fin d)) : Prop :=
  (∀ j, C j ≠ ∅ ∧ C j ≠ univ) ∧ Function.Injective C ∧ ∀ i j, C i ≠ (C j)ᶜ

/-- The retained side always contains the same distinguished axis. -/
def orientTest (u : Fin d) (S : Finset (Fin d)) := if u ∈ S then S else Sᶜ

theorem mem_orientTest (u : Fin d) (S : Finset (Fin d)) : u ∈ orientTest u S := by
  unfold orientTest
  split <;> simp_all

theorem cutError_orientTest (n : ℕ) (X : Arr F a) (u : Fin d) (S : Finset (Fin d)) :
    cutError n X (orientTest u S) = cutError n X S := by
  unfold orientTest
  split
  · rfl
  exact cutError_compl _ _ _

/-- The original marked list and the selected cuts have the same maximum
error at every positive rank. The choice depends only on the marked list. -/
theorem distinct_test_list (u : Fin d) (C : Fin m → Finset (Fin d)) :
    ∃ (k : ℕ) (D : Fin k → Finset (Fin d)), k ≤ m ∧ DistinctTests D ∧
      (∀ i, ∃ j, D i = C j ∨ D i = (C j)ᶜ) ∧
      ∀ (F : Type) [RCLike F] (n : ℕ), 1 ≤ n →
        ∀ {a : Fin d → ℕ} (X : Arr F a), testError n X D = testError n X C := by
  let S := (univ.image (fun j => orientTest u (C j))).erase univ
  let e := (Fintype.equivFin (↥S)).symm
  let D := fun i => (e i).val
  have hmem (i) : D i ∈ S := (e i).property
  have hex (i) : ∃ j, D i = orientTest u (C j) := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (mem_erase.mp (hmem i)).2
    exact ⟨j,hj.symm⟩
  have hu (i) : u ∈ D i := by
    obtain ⟨j,hj⟩ := hex i
    rw [hj]
    exact mem_orientTest _ _
  have hinj : Function.Injective D := fun _ _ h => e.injective (Subtype.ext h)
  refine ⟨_,D,?_,⟨?_,hinj,?_⟩,?_,?_⟩
  · rw [Fintype.card_coe]
    exact card_erase_le.trans (card_image_le.trans_eq (by simp))
  · exact fun i => ⟨ne_empty_iff_nonempty.mpr ⟨u,hu i⟩,(mem_erase.mp (hmem i)).1⟩
  · intro i j hij
    exact mem_compl.mp (show u ∈ (D j)ᶜ from hij ▸ hu i) (hu j)
  · intro i
    obtain ⟨j,hj⟩ := hex i
    refine ⟨j,?_⟩
    rw [hj,orientTest]
    split <;> simp
  intro F _ n hn a X
  apply le_antisymm
  · apply (testError_le_iff _ _ _ (testError_nonneg _ _ _)).mpr
    intro i
    obtain ⟨j,hj⟩ := hex i
    rw [hj,cutError_orientTest]
    exact cutError_le_testError _ _ _ _
  apply (testError_le_iff _ _ _ (testError_nonneg _ _ _)).mpr
  intro j
  rw [← cutError_orientTest n X u (C j)]
  by_cases h : orientTest u (C j) = univ
  · rw [h,cutError_univ _ hn]
    exact testError_nonneg _ _ _
  have hs : orientTest u (C j) ∈ S :=
    mem_erase.mpr ⟨h,mem_image_of_mem (fun i => orientTest u (C i)) (mem_univ j)⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨_,hs⟩
  have he : D i = orientTest u (C j) := congrArg Subtype.val hi
  rw [← he]
  exact cutError_le_testError _ _ _ _


/-- The first conclusion of Theorem S1.1 using only distinct nontrivial
unoriented cuts. The counting condition concerns the original marked list. -/
theorem distinct_logarithmic_tests (n : ℕ) (hn : 1 ≤ n) :
    ∃ (A : ℝ) (b : ℕ), 0 < A ∧ 0 < b ∧ ∀ d : ℕ, 2 ≤ d →
      ∃ (k : ℕ) (D : Fin k → Finset (Fin d)), (k : ℝ) ≤ A * log (2 * d) ∧
        DistinctTests D ∧ TestMax ℝ n b D ∧ TestMax ℂ n b D := by
  obtain ⟨A,b,hA,hb,h⟩ := logarithmic_tests n hn
  refine ⟨A,b,hA,hb,?_⟩
  intro d hd
  obtain ⟨C,hL,_,hR,hC⟩ := h d hd
  obtain ⟨k,D,hk,hD,_,he⟩ := distinct_test_list ⟨0,by omega⟩ C
  refine ⟨k,D,(Nat.cast_le.mpr hk).trans hL,hD,?_,?_⟩
  · intro a X
    rw [he ℝ n hn X]
    exact hR X
  intro a X
  rw [he ℂ n hn X]
  exact hC X

/-- Both conclusions with a single unrepeated list and common constants
for both fields, given the main approximation estimate. -/
theorem distinct_joint_tests {K : ℝ} (n : ℕ) (hn : 1 ≤ n)
    (hN : 1 ≤ N) (hK : 0 < K) (mr : MetricClaim ℝ n N K) (mc : MetricClaim ℂ n N K) :
    ∃ (A : ℝ) (b : ℕ) (B : ℝ), 0 < A ∧ 0 < b ∧ 0 < B ∧ 0 < testExponent N b ∧
      ∀ d : ℕ, 2 ≤ d → ∃ (k : ℕ) (D : Fin k → Finset (Fin d)),
        (k : ℝ) ≤ A * log (2 * d) ∧ DistinctTests D ∧ TestMax ℝ n b D ∧ TestMax ℂ n b D ∧
        TestJoint ℝ n B (testExponent N b) D ∧ TestJoint ℂ n B (testExponent N b) D := by
  obtain ⟨A,b,hA,hb,h⟩ := distinct_logarithmic_tests n hn
  refine ⟨A,b,K ^ testInterpolation N b,hA,hb,rpow_pos_of_pos hK _,testExponent_pos hN b,?_⟩
  intro d hd
  obtain ⟨k,D,hL,hD,hR,hC⟩ := h d hd
  exact ⟨k,D,hL,hD,hR,hC,hR.joint hd hN hK mr,hC.joint hd hN hK mc⟩

end SimApprox
end
end

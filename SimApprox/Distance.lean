module

public import SimApprox.Core.Minors
public import SimApprox.Cut.SmallCuts
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Distances to the rank constraints

Use the Euclidean norm of the full coefficient vector. The standard
norm on the unbundled array would give the wrong distance.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Metric

variable {F : Type} [RCLike F] {d n : ℕ} {m : Fin d → ℕ}

/-- Rank constraints imposed on a single vector for a prescribed family of cuts. -/
def rankSet (F : Type) [RCLike F] (m : Fin d → ℕ) (n : ℕ) (C : Set (Finset (Fin d))) :
    Set (EuclideanSpace F (FullIdx m)) :=
  {x | ∀ S ∈ C, (flat S x.ofLp).rank ≤ n}

theorem rankSet_closed (F : Type) [RCLike F] (m : Fin d → ℕ) (n : ℕ)
    (C : Set (Finset (Fin d))) : IsClosed (rankSet F m n C) := by
  simp only [rankSet, rank_le_iff_minors, Set.ofPred_forall]
  refine isClosed_iInter fun S => isClosed_iInter fun _ =>
    isClosed_iInter fun r => isClosed_iInter fun c => isClosed_eq ?_ continuous_const
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact (EuclideanSpace.proj _).continuous

theorem rankSet_zero (F : Type) [RCLike F] (m : Fin d → ℕ) (n : ℕ)
    (C : Set (Finset (Fin d))) : 0 ∈ rankSet F m n C := by
  intro S _
  change (0 : Matrix (Coord m S) (Coord m Sᶜ) F).rank ≤ n
  rw [Matrix.rank_zero]
  exact Nat.zero_le _

def rankDistance (n : ℕ) (X : Arr F m) (C : Set (Finset (Fin d))) : ℝ :=
  infDist (WithLp.toLp 2 X) (rankSet F m n C)

def cutError (n : ℕ) (X : Arr F m) (S : Finset (Fin d)) : ℝ :=
  rankDistance n X {S}

def jointError (n : ℕ) (X : Arr F m) : ℝ := rankDistance n X Set.univ

def maxError (n : ℕ) (X : Arr F m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (cutError n X)

theorem dist_array_sq (X Y : Arr F m) :
    dist (WithLp.toLp 2 X) (WithLp.toLp 2 Y) ^ 2 = sqF (X-Y) := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  rfl

theorem rankDistance_attained (n : ℕ) (X : Arr F m) (C : Set (Finset (Fin d))) :
    ∃ Y : Arr F m, (∀ S ∈ C, (flat S Y).rank ≤ n) ∧ sqF (X-Y) = rankDistance n X C ^ 2 := by
  let := FiniteDimensional.proper F (EuclideanSpace F (FullIdx m))
  obtain ⟨Y,hy,he⟩ := (rankSet_closed F m n C).exists_infDist_eq_dist
    ⟨0,rankSet_zero F m n C⟩ (WithLp.toLp 2 X)
  refine ⟨Y.ofLp,hy,?_⟩
  rw [rankDistance,he,← dist_array_sq]

theorem rankDistance_sq_le (X Y : Arr F m) {C : Set (Finset (Fin d))}
    (h : ∀ S ∈ C, (flat S Y).rank ≤ n) :
    rankDistance n X C ^ 2 ≤ sqF (X-Y) := by
  rw [← dist_array_sq]
  exact pow_le_pow_left₀ infDist_nonneg
    (infDist_le_dist_of_mem (show WithLp.toLp 2 Y ∈ rankSet F m n C from h)) 2

theorem rankDistance_lipschitz (n : ℕ) (X Y : Arr F m) (C : Set (Finset (Fin d))) :
    |rankDistance n X C - rankDistance n Y C| ≤ Real.sqrt (sqF (X-Y)) := by
  rw [← dist_array_sq, Real.sqrt_sq dist_nonneg, ← Real.dist_eq]
  simpa only [rankDistance, NNReal.coe_one, one_mul] using
    (lipschitz_infDist_pt (rankSet F m n C)).dist_le_mul (WithLp.toLp 2 X) (WithLp.toLp 2 Y)

theorem cutError_nonneg (n : ℕ) (X : Arr F m) (S : Finset (Fin d)) :
    0 ≤ cutError n X S := infDist_nonneg

theorem jointError_nonneg (n : ℕ) (X : Arr F m) : 0 ≤ jointError n X := infDist_nonneg

theorem cutError_le_maxError (n : ℕ) (X : Arr F m) (S : Finset (Fin d)) :
    cutError n X S ≤ maxError n X := Finset.le_sup' _ (Finset.mem_univ S)

theorem maxError_nonneg (n : ℕ) (X : Arr F m) : 0 ≤ maxError n X :=
  (cutError_nonneg n X ∅).trans (cutError_le_maxError _ _ _)

theorem maxError_eq_cutError (n : ℕ) (X : Arr F m) :
    ∃ S, maxError n X = cutError n X S := by
  obtain ⟨S,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (cutError n X)
  exact ⟨S,he⟩

theorem maxError_lipschitz (n : ℕ) (X Y : Arr F m) :
    |maxError n X - maxError n Y| ≤ Real.sqrt (sqF (X-Y)) := by
  obtain ⟨S,hS⟩ := maxError_eq_cutError n X
  obtain ⟨T,hT⟩ := maxError_eq_cutError n Y
  have h (A) : |cutError n X A - cutError n Y A| ≤ Real.sqrt (sqF (X-Y)) :=
    rankDistance_lipschitz n X Y {A}
  rw [abs_le]
  constructor
  · linarith only [(abs_le.mp (h T)).1,cutError_le_maxError n X T,hT]
  · linarith only [(abs_le.mp (h S)).2,cutError_le_maxError n Y S,hS]

theorem jointError_attained (n : ℕ) (X : Arr F m) :
    ∃ Y : Arr F m, AllCuts n Y ∧ sqF (X-Y) = jointError n X ^ 2 := by
  obtain ⟨Y,hY,he⟩ := rankDistance_attained n X Set.univ
  exact ⟨Y, fun S => hY S (Set.mem_univ _),he⟩

theorem jointError_sq_le {Y : Arr F m} (X : Arr F m) (h : AllCuts n Y) :
    jointError n X ^ 2 ≤ sqF (X-Y) := rankDistance_sq_le X Y (fun S _ => h S)

theorem cutBudget_iff {X : Arr F m} {S : Finset (Fin d)} {η : ℝ} :
    CutBudget n X S η ↔ cutError n X S ^ 2 ≤ η := by
  constructor
  · rintro ⟨Y,hY,he⟩
    exact (rankDistance_sq_le X Y (C := {S}) (by simpa using hY)).trans he
  intro h
  obtain ⟨Y,hY,he⟩ := rankDistance_attained n X {S}
  exact ⟨Y,hY S rfl,he.trans_le h⟩

theorem cutwise_iff_maxError {X : Arr F m} {η : ℝ} :
    Cutwise n X η ↔ maxError n X ^ 2 ≤ η := by
  constructor
  · intro h
    obtain ⟨S,hS⟩ := maxError_eq_cutError n X
    rw [hS]
    exact cutBudget_iff.mp (h S)
  exact fun h S => cutBudget_iff.mpr
    ((pow_le_pow_left₀ (cutError_nonneg n X S) (cutError_le_maxError n X S) 2).trans h)

theorem maxError_le_jointError (n : ℕ) (X : Arr F m) :
    maxError n X ≤ jointError n X := by
  obtain ⟨Y,hY,he⟩ := jointError_attained n X
  have hsq : maxError n X ^ 2 ≤ jointError n X ^ 2 :=
    cutwise_iff_maxError.mp fun S => ⟨Y,hY S,he.le⟩
  exact le_of_sq_le_sq hsq (jointError_nonneg n X)

/-- The minimum over matrices in the paper is attained and agrees with
the distance to the corresponding coordinate rank locus. -/
theorem cutError_minimum (n : ℕ) (X : Arr F m) (S : Finset (Fin d)) :
    IsLeast {z : ℝ | ∃ A : Matrix (Coord m S) (Coord m Sᶜ) F, A.rank ≤ n ∧
      matrixSqF (flat S X - A) = z} (cutError n X S ^ 2) := by
  constructor
  · obtain ⟨Y,hY,he⟩ := rankDistance_attained n X {S}
    exact ⟨flat S Y,hY S rfl,(sqF_sub_eq_sum_flat S X Y).symm.trans he⟩
  rintro z ⟨A,hA,rfl⟩
  let Y := (flatEquiv F m S).symm A
  have hY : flat S Y = A := (flatEquiv F m S).apply_symm_apply A
  apply cutBudget_iff.mp
  exact ⟨Y, by rwa [hY], by rw [sqF_sub_eq_sum_flat S, hY]; exact le_rfl⟩

theorem jointError_le_norm (n : ℕ) (X : Arr F m) :
    jointError n X ≤ Real.sqrt (sqF X) := by
  have h : AllCuts n (0 : Arr F m) := fun S => rankSet_zero F m n Set.univ S (Set.mem_univ _)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (sqF_nonneg _)]
  simpa only [sub_zero] using jointError_sq_le X h

/-- The common small-side exponent can also be used directly on distances. -/
theorem small_sides_distance (n : ℕ) (hn : 1 ≤ n) :
    ∃ p : ℕ, 0 < p ∧
      (∀ {d : ℕ}, 1 ≤ d → ∀ {m : Fin d → ℕ} (X : Arr ℝ m) (ε : ℝ), 0 ≤ ε →
        (∀ S, S.card ≤ n → cutError n X S ≤ ε) → maxError n X ≤ (d : ℝ)^p * ε) ∧
      (∀ {d : ℕ}, 1 ≤ d → ∀ {m : Fin d → ℕ} (X : Arr ℂ m) (ε : ℝ), 0 ≤ ε →
        (∀ S, S.card ≤ n → cutError n X S ≤ ε) → maxError n X ≤ (d : ℝ)^p * ε) := by
  obtain ⟨p,hr,hc⟩ := small_sides n hn
  refine ⟨p+1, Nat.succ_pos _, ?_, ?_⟩
  all_goals
    intro d hd m X ε he h
    have hw : ∀ S, S.card ≤ n → CutBudget n X S (ε^2) :=
      fun S hs => cutBudget_iff.mpr (pow_le_pow_left₀ (cutError_nonneg n X S) (h S hs) _)
    have ht : Cutwise n X ((d : ℝ)^p * ε^2) := by
      first | exact hr hd X _ (sq_nonneg _) hw | exact hc hd X _ (sq_nonneg _) hw
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ← pow_mul]
    exact (cutwise_iff_maxError.mp ht).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr hd) (by omega)) (sq_nonneg _))

end SimApprox
end
end

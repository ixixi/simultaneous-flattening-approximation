module

public import SimApprox.Entropy.Strong
public import SimApprox.Supplement.Reduction

/-! # Entropy of a permuted cut matrix

Recover the ordered squared singular values by differencing optimal
errors. Padding with zeros and dividing by the common total mass
then gives the entropy used by the testing estimate.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Finset Matrix Real

variable {I J F : Type} [Fintype I] [Fintype J] [DecidableEq I]
  [RCLike F] {d R : ℕ}

private theorem permuted_tail {m : Fin d → ℕ} (X : Arr F m) (A : Finset (Fin d))
    (e : I ≃ Coord m A) (f : J ≃ Coord m Aᶜ) (k : ℕ) :
    let M := (flat A X).submatrix e f
    ∑ i : Fin (Fintype.card I) with k ≤ i.val, singularSq M i = cutError k X A ^ 2 := by
  intro M
  have hm := best_approximation M k
  simp_rw [singularValue_sq] at hm
  apply le_antisymm
  · obtain ⟨Y,hy,he⟩ := (cutError_minimum k X A).1
    exact hm.2 ⟨Y.submatrix e f,(Matrix.rank_submatrix _ _ _).trans_le hy,
      (matrixSqF_reindex e f (flat A X - Y)).trans he⟩
  obtain ⟨Y,hy,he⟩ := hm.1
  let Z := Y.submatrix e.symm f.symm
  refine (cutError_minimum k X A).2 ⟨Z,(Matrix.rank_submatrix _ _ _).trans_le hy,?_⟩
  have hz : (flat A X - Z).submatrix e f = M - Y := by
    ext i j
    simp [Z,M]
  rw [← matrixSqF_reindex e f,hz,he]

theorem gramEntropy_cut (hR : 1 ≤ R) (X : Arr F (fun _ : Fin d => R))
    (A : Finset (Fin d)) (e : I ≃ Coord (fun _ : Fin d => R) A)
    (f : J ≃ Coord (fun _ : Fin d => R) Aᶜ) :
    gramEntropy ((flat A X).submatrix e f) =
      finiteEntropy (fun i => cutSpectrum X A i ^ 2) := by
  let M := (flat A X).submatrix e f
  have hcard := Fintype.card_congr e
  have hc := hcard.trans_le (card_uniform_coord_le hR A)
  let g : ℕ → ℝ := fun i => -(singularValue (flat A X) i ^ 2 *
    log (singularValue (flat A X) i ^ 2))
  have h : ∀ i : Fin (Fintype.card I), singularSq M i =
      cutSpectrum X A (Fin.castLE hc i) ^ 2 := by
    intro i
    rw [cutSpectrum_sq hR,← permuted_tail X A e f,← permuted_tail X A e f]
    change singularSq M i = (∑ j with i.val ≤ j.val, singularSq M j) -
      ∑ j with i.val+1 ≤ j.val, singularSq M j
    let s := univ.filter fun j : Fin (Fintype.card I) => i.val ≤ j.val
    have hs : s.erase i = univ.filter fun j : Fin (Fintype.card I) => i.val+1 ≤ j.val := by
      ext j
      simp only [s,mem_erase,mem_filter,mem_univ,true_and]
      omega
    rw [eq_sub_iff_add_eq,← hs]
    exact add_sum_erase s (singularSq M) (by simp [s])
  refine (sum_congr rfl fun i _ => congrArg (fun u => -(u * log u)) (h i)).trans ?_
  change (∑ i : Fin (Fintype.card I), g i.val) = ∑ i : Fin (R^d), g i.val
  rw [Fin.sum_univ_eq_sum_range g,Fin.sum_univ_eq_sum_range g]
  refine sum_subset (range_mono hc) fun i _ hi => ?_
  have hi' := hcard.ge.trans (le_of_not_gt fun h => hi (mem_range.mpr h))
  simp only [g,singularValue,dite_eq_right (not_lt.mpr hi')]
  norm_num

theorem spectralEntropy_from_gram (hR : 1 ≤ R) (X : Arr F (fun _ : Fin d => R))
    (hX : 0 < sqF X) (A : Finset (Fin d)) (e : I ≃ Coord (fun _ : Fin d => R) A)
    (f : J ≃ Coord (fun _ : Fin d => R) Aᶜ) :
    spectralEntropy (cutSpectrum X A) (√(sqF X)) =
      (gramEntropy ((flat A X).submatrix e f) + sqF X * log (sqF X)) / sqF X := by
  rw [gramEntropy_cut hR,spectralEntropy,sq_sqrt hX.le]
  unfold finiteEntropy
  conv_rhs => arg 1; arg 2; arg 1; rw [← cutSpectrum_mass hR X A]
  rw [sum_mul,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  by_cases hi : cutSpectrum X A i ^ 2 = 0
  · simp [hi]
  rw [log_div hi hX.ne']
  ring

end SimApprox
end
end

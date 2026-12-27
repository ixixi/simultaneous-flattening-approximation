module

public import SimApprox.Cut.Isometry
public import SimApprox.Distance

/-! # A four-axis obstruction to testing only prefix cuts

The normalized product of Bell pairs has small prefix ranks. Its
alternating flattening is half the four-by-four identity, giving a
positive distance to the simultaneous rank-two locus. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

/-- The two Bell pairs on the first two and last two binary axes. -/
def bellPairs (F : Type) [RCLike F] : Arr F (fun _ : Fin 4 => 2) :=
  fun x => if x 0 = x 1 ∧ x 2 = x 3 then 1 / 2 else 0

variable {F : Type} [RCLike F]

private theorem rank_of_half_minor {I J : Type} [Fintype J] {s : ℕ}
    (A : Matrix I J F) (u : Fin s → I) (v : Fin s → J)
    (h : ∀ i j, A (u i) (v j) = if i = j then 1 / 2 else 0) :
    s ≤ A.rank := by
  have he : A.submatrix u v = (1 / 2 : F) • (1 : Matrix (Fin s) (Fin s) F) := by
    ext i j
    simp only [Matrix.submatrix_apply, h, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hr := Matrix.rank_submatrix_le A u v
  rw [he, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (by norm_num : (1 / 2 : F) ≠ 0)),
    Matrix.rank_one, Fintype.card_fin] at hr
  exact hr

/-- Exact ranks of the three nontrivial prefix flattenings. -/
theorem bellPairs_prefix_ranks (F : Type) [RCLike F] :
    (flat {0} (bellPairs F)).rank = 2 ∧
    (flat {0, 1} (bellPairs F)).rank = 1 ∧
    (flat {0, 1, 2} (bellPairs F)).rank = 2 := by
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · apply (Matrix.rank_le_card_height _).trans
    simp [Coord]
  · apply rank_of_half_minor _ (fun i _ => i) (fun j _ => j)
    intro i j
    change (if i = j ∧ j = j then (1 / 2 : F) else 0) = _
    simp
  · let S : Finset (Fin 4) := {0, 1}
    let u : Coord (fun _ => 2) S → F := fun x =>
      if x ⟨0, by decide⟩ = x ⟨1, by decide⟩ then 1 / 2 else 0
    let v : Coord (fun _ => 2) Sᶜ → F := fun x =>
      if x ⟨2, by decide⟩ = x ⟨3, by decide⟩ then 1 else 0
    have he : flat S (bellPairs F) = Matrix.vecMulVec u v := by
      ext x y
      rw [Matrix.vecMulVec_apply]
      change (if x ⟨0, by decide⟩ = x ⟨1, by decide⟩ ∧ y ⟨2, by decide⟩ = y ⟨3, by decide⟩
          then (1 / 2 : F) else 0) = _
      simp only [u, v, mul_ite, mul_one, mul_zero, ite_and]
      split_ifs <;> rfl
    exact he ▸ Matrix.rank_vecMulVec_le u v
  · apply rank_of_half_minor _ (fun _ _ => 0) (fun _ _ => 0)
    intro i j
    rw [ite_eq_left (Subsingleton.elim i j)]
    rfl
  · apply (Matrix.rank_le_card_width _).trans
    rw [show ({0, 1, 2} : Finset (Fin 4))ᶜ = {3} by decide]
    simp [Coord]
  · apply rank_of_half_minor _ (fun i _ => i) (fun j _ => j)
    intro i j
    change (if i = i ∧ i = j then (1 / 2 : F) else 0) = _
    simp

private abbrev Bits := Fin 2 × Fin 2
private abbrev axes : Fin 4 → ℕ := fun _ => 2
private abbrev crossCut : Finset (Fin 4) := {0, 2}

private def pairIndex (S : Finset (Fin 4)) (i j : Fin 4) (hi : i ∈ S)
    (hj : j ∈ S) (hne : j ≠ i) (hc : S.card = 2) : Bits ≃ Coord axes S :=
  Equiv.ofBijective (fun p t => if t.val = i then p.1 else p.2) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro p q h
      exact Prod.ext (by simpa using congrFun h ⟨i, hi⟩)
        (by simpa [hne] using congrFun h ⟨j, hj⟩)
    · simp [Bits, Coord, axes, hc])

/-- The alternating cut 13|24 becomes half the identity after indexing
both sides by pairs of bits. -/
theorem bellPairs_cross (F : Type) [RCLike F] :
    ∃ (e : (Fin 2 × Fin 2) ≃ Coord (fun _ => 2) ({0, 2} : Finset (Fin 4)))
      (f : (Fin 2 × Fin 2) ≃ Coord (fun _ => 2) ({0, 2} : Finset (Fin 4))ᶜ),
      (flat {0, 2} (bellPairs F)).submatrix e f =
        (1 / 2 : F) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F) := by
  let e := pairIndex crossCut 0 2 (by decide) (by decide) (by decide) (by decide)
  let f := pairIndex crossCutᶜ 1 3 (by decide) (by decide) (by decide) (by decide)
  refine ⟨e, f, ?_⟩
  ext x y
  change (if x.1 = y.1 ∧ x.2 = y.2 then (1 / 2 : F) else 0) =
    ((1 / 2 : F) • (1 : Matrix Bits Bits F)) x y
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Prod.ext_iff]

private theorem matrixSqF_half (M : Matrix Bits Bits F) :
    matrixSqF ((1 / 2 : F) • M) = 1 / 4 * matrixSqF M := by
  have hn : ‖(1 / 2 : F)‖ ^ 2 = 1 / 4 := by norm_num
  simp only [matrixSqF, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, hn,
    ← Finset.mul_sum]

private theorem matrixSqF_of_projection (P : Matrix Bits Bits F)
    (hs : Pᴴ = P) (hp : P * P = P) : (matrixSqF P : F) = P.trace := by
  calc
    (matrixSqF P : F) = (Pᴴ * P).trace := by
      rw [matrixSqF, Finset.sum_comm, Matrix.trace]
      simp only [RCLike.ofReal_sum, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        RCLike.star_def, RCLike.ofReal_pow]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        (RCLike.mul_conj (P i j)).symm.trans (mul_comm _ _)
    _ = _ := by rw [hs, hp]

private theorem half_identity_lower (A : Matrix Bits Bits F) (ha : A.rank ≤ 2) :
    1 / 2 ≤ matrixSqF ((1 / 2 : F) • (1 : Matrix Bits Bits F) - A) := by
  obtain ⟨r, D, hr, hD, hfix⟩ := exists_column_frame A
  let P := D * Dᴴ
  have hs : Pᴴ = P := by simp [P]
  have hp : P * P = P := by
    unfold P
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ, hD, Matrix.one_mul]
  have hQ : matrixSqF (1 - P) = 4 - (r : ℝ) := by
    apply RCLike.ofReal_injective (K := F)
    rw [matrixSqF_of_projection _ (by simp [hs]) (by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp, sub_self, sub_zero])]
    rw [Matrix.trace_sub, Matrix.trace_one, show P = D * Dᴴ from rfl, Matrix.trace_mul_comm,
        hD, Matrix.trace_one]
    rw [RCLike.ofReal_sub, RCLike.ofReal_ofNat, RCLike.ofReal_natCast]
    norm_num [Bits]
  let X := (1 / 2 : F) • (1 : Matrix Bits Bits F)
  have he := matrixSqF_projection_step P hs hp X X A hfix
  rw [sub_self, show matrixSqF (0 : Matrix Bits Bits F) = 0 by simp [matrixSqF],
    add_zero] at he
  refine le_trans ?_ he
  unfold X
  rw [Matrix.mul_smul, Matrix.mul_one, ← smul_sub, matrixSqF_half, hQ]
  have hr' : (r : ℝ) ≤ 2 := by exact_mod_cast hr.trans ha
  linarith only [hr']

/-- The chosen coefficient 1/2 normalizes the tensor. -/
theorem bellPairs_sqF (F : Type) [RCLike F] : sqF (bellPairs F) = 1 := by
  obtain ⟨e, f, h⟩ := bellPairs_cross F
  rw [sqF_eq_sum_flat {0, 2}]
  change matrixSqF (flat {0, 2} (bellPairs F)) = _
  rw [← matrixSqF_reindex e f, h, matrixSqF_half]
  have he : matrixSqF (1 : Matrix Bits Bits F) = 4 := by
    apply RCLike.ofReal_injective (K := F)
    rw [matrixSqF_of_projection _ (by simp) (by simp), Matrix.trace_one]
    rw [RCLike.ofReal_ofNat]
    norm_num [Bits]
  rw [he]
  norm_num

/-- Every simultaneous rank-two witness incurs squared error at least 1/2. -/
theorem bellPairs_lower (Y : Arr F (fun _ : Fin 4 => 2)) (h : AllCuts 2 Y) :
    1 / 2 ≤ sqF (bellPairs F - Y) := by
  obtain ⟨e, f, hcross⟩ := bellPairs_cross F
  have hr := h {0, 2}
  rw [← Matrix.rank_submatrix _ e f] at hr
  have he := half_identity_lower _ hr
  rw [← hcross] at he
  rw [sqF_sub_eq_sum_flat {0, 2}]
  change 1 / 2 ≤ matrixSqF (flat {0, 2} (bellPairs F) - flat {0, 2} Y)
  rw [← matrixSqF_reindex e f]
  exact he

/-- Prefix ranks at most two do not force a small simultaneous error. -/
theorem bellPairs_jointError (F : Type) [RCLike F] :
    1 / Real.sqrt 2 ≤ jointError 2 (bellPairs F) := by
  obtain ⟨Y, hY, he⟩ := jointError_attained 2 (bellPairs F)
  have h := bellPairs_lower Y hY
  rw [he] at h
  have hsq := Real.sqrt_le_iff.mpr ⟨jointError_nonneg _ _, h⟩
  rwa [Real.sqrt_div (by norm_num), Real.sqrt_one] at hsq

end SimApprox
end
end

module

public import SimApprox.Extract.PairSlices
public import SimApprox.Extract.Commute

/-! # Uniform commutator estimate for pairs of active sites

Contract the fitted double slices using the unit coefficients of the
good contraction. Its lower bound allows cancellation of the double
reference slice with the same constants for every pair. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {I J K F : Type} [RCLike F] {q n r : ℕ} {δ R ε : ℝ}

section Weighted
variable [Fintype I] [Fintype J] [Fintype K]

private def weightedRead (f : I → F) (B : I → Matrix J K F) : Matrix J K F :=
  contractColumn f (Matrix.of fun j p => B p.2 j p.1)

private theorem weightedRead_bound (f : I → F) (hf : (∑ i, ‖f i‖ ^ 2) = 1)
    (B : I → Matrix J K F) (h : ∀ i, matrixSqF (B i) ≤ R) :
    matrixSqF (weightedRead f B) ≤ Fintype.card I * R := by
  apply (matrixSqF_contractColumn f hf (Matrix.of fun j p => B p.2 j p.1)).trans
  have hs : ∑ i, matrixSqF (B i) ≤ Fintype.card I * R := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  apply le_trans _ hs
  simp only [matrixSqF, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm (s := Finset.univ (α := I))]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

omit [Fintype J] in
private theorem weightedRead_error (f : I → F) (B : I → Matrix J K F)
    (A : Matrix J K F) (D : I → Matrix K K F) :
    weightedRead f B - A * weightedRead f D = weightedRead f (fun i => B i - A * D i) := by
  ext j k
  simp only [weightedRead, contractColumn, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply,
    mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Weighted

variable {U : Matrix (FullIdx (fun _ : Fin q => n)) (Fin r) F} {a₀ : Fin n}
    {E : Finset (Fin q)} {M : Fin q → Fin n → Matrix (Fin r) (Fin r) F}

/-- Every active pair admits a contraction approximated by the reference
double slice times a matrix D of controlled squared norm. -/
theorem SliceRelations.pair_contraction (h : SliceRelations U a₀ E M δ R ε)
    (hR : 0 ≤ R) (hε : 0 ≤ ε) {i j : Fin q} (hij : i ≠ j) (hi : i ∉ E) (hj : j ∉ E) :
    ∃ (W : Matrix (Coord (fun _ => n) ({i,j} : Finset (Fin q))ᶜ) (Fin r) F)
      (D : Matrix (Fin r) (Fin r) F),
      SliceLower W δ ∧ matrixSqF D ≤ (n : ℝ) ^ 2 * R ^ 2 ∧
      matrixSqF (W - pairSlice U i j a₀ a₀ * D) ≤ (n : ℝ) ^ 2 * (2 * (ε + ε * R)) := by
  let S : Finset (Fin q) := {i,j}
  let C := Coord (fun _ => n) S
  have hs : Disjoint S E := by simp [S, hi, hj]
  have hc : S.card = 2 := by simp [S, hij]
  have hC : (Fintype.card C : ℝ) = (n : ℝ) ^ 2 := by simp [C, Coord, hc]
  obtain ⟨f,hf,hw⟩ := h.pair S hs hc
  let a := fun u : C => u ⟨i, by simp [S]⟩
  let b := fun u : C => u ⟨j, by simp [S]⟩
  have hu (u : C) : pairCoord i j (a u) (b u) = u := by
    funext t
    obtain ⟨t, ht⟩ := t
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simp [pairCoord, a]
    obtain rfl := Finset.mem_singleton.mp ht
    simp [pairCoord, b, Ne.symm hij]
  let P := fun u : C => M i (a u) * M j (b u)
  let A := pairSlice U i j a₀ a₀
  refine ⟨_, weightedRead f P, hw, ?_, ?_⟩
  · rw [← hC]
    apply weightedRead_bound f hf P
    intro u
    rw [sq]
    exact (matrixSqF_mul_le _ _).trans (mul_le_mul
      (h.bound i hi _) (h.bound j hj _) (matrixSqF_nonneg _) hR)
  change matrixSqF (weightedRead f (blockSlice U S) - A * weightedRead f P) ≤ _
  rw [weightedRead_error, ← hC]
  apply weightedRead_bound f hf
  intro u
  have he := h.pair_product hε hij hi hj (a u) (b u)
  unfold pairSlice at he
  rw [hu u] at he
  exact he

/-- The cost of replacing an ordered double slice by the commuted
product is uniform in the chosen pair and both coordinate values. -/
theorem SliceRelations.commutator (h : SliceRelations U a₀ E M δ R ε)
    (hδ : 0 < δ) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hsmall : 4 * ((n : ℝ) ^ 2 * (2 * (ε + ε * R))) ≤ δ)
    {i j : Fin q} (hij : i ≠ j) (hi : i ∉ E) (hj : j ∉ E) (a b : Fin n) :
    δ * matrixSqF (M i a * M j b - M j b * M i a) ≤
      32 * ((n : ℝ) ^ 2 * R ^ 2) * (ε + ε * R) := by
  obtain ⟨W,D,hw,hd,he⟩ := h.pair_contraction hR hε hij hi hj
  let A := pairSlice U i j a₀ a₀
  let X := pairSlice U i j a a₀
  let Z := pairSlice U i j a₀ b
  let Y := pairSlice U i j a b
  have hc := matrixSqF_slice_commutator A W X Z Y D (M i a) (M j b) hδ
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans hsmall) hw
  have hx := add_le_add (h.pair_right hij hj a b)
    (mul_le_mul (h.pair_left hi j a a₀) (h.bound j hj b) (matrixSqF_nonneg _) hε)
  have hz := add_le_add (h.pair_left hi j a b)
    (mul_le_mul (h.pair_right hij hj a₀ b) (h.bound i hi a) (matrixSqF_nonneg _) hε)
  refine hc.trans ?_
  have hd0 := matrixSqF_nonneg D
  apply (mul_le_mul_of_nonneg_left (add_le_add hx hz) (show 0 ≤ 16 * matrixSqF D by positivity)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity))
    (by positivity)).trans_eq
  ring

end SimApprox
end
end

module

public import SimApprox.Supplement.Intersection
public import SimApprox.Singular.Cap

/-! # A common index type for all cut spectra

Padding with zeros to the size of the full array lets us compare spectra
on complementary cuts and use a single finite sample space for entropy.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Finset Matrix

variable {F : Type} [RCLike F] {d R : ℕ}

/-- All singular values in decreasing order, padded by zeros. -/
def cutSpectrum (W : Arr F (fun _ : Fin d => R)) (B : Finset (Fin d))
    (i : Fin (R^d)) : ℝ := singularValue (flat B W) i.val

theorem cutSpectrum_nonneg (W : Arr F (fun _ : Fin d => R)) (B : Finset (Fin d))
    (i : Fin (R^d)) : 0 ≤ cutSpectrum W B i := singularValue_nonneg _ _

theorem cutSpectrum_antitone (W : Arr F (fun _ : Fin d => R)) (B : Finset (Fin d)) :
    Antitone (cutSpectrum W B) := fun _ _ h => singularValue_antitone (flat B W) h

theorem card_uniform_coord_le (hR : 1 ≤ R) (B : Finset (Fin d)) :
    Fintype.card (Coord (fun _ : Fin d => R) B) ≤ R^d := by
  change Fintype.card (B → Fin R) ≤ _
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  exact pow_le_pow_right₀ hR ((card_le_univ B).trans_eq (Fintype.card_fin _))

private theorem extend_tail {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ)
    (hf : ∀ i, a ≤ i → f i = 0) (k : ℕ) :
    (∑ i : Fin b with k ≤ i.val, f i.val) = ∑ i : Fin a with k ≤ i.val, f i.val := by
  let g := fun i => if k ≤ i then f i else 0
  rw [sum_filter,sum_filter,Fin.sum_univ_eq_sum_range g,Fin.sum_univ_eq_sum_range g]
  symm
  refine sum_subset (range_mono hab) fun i _ hi => ?_
  simp [g,hf i (le_of_not_gt (fun h => hi (mem_range.mpr h)))]

theorem cutSpectrum_tail (hR : 1 ≤ R) (W : Arr F (fun _ : Fin d => R))
    (B : Finset (Fin d)) (n : ℕ) :
    (∑ i : Fin (R^d) with n ≤ i.val, cutSpectrum W B i ^ 2) = cutError n W B ^ 2 := by
  apply Eq.trans _ ((cutError_minimum n W B).unique (best_approximation (flat B W) n)).symm
  exact extend_tail (card_uniform_coord_le hR B) (fun i => singularValue (flat B W) i ^ 2)
    (fun i hi => by rw [singularValue,dite_eq_right (not_lt.mpr hi)]; norm_num) n

theorem cutSpectrum_mass (hR : 1 ≤ R) (W : Arr F (fun _ : Fin d => R))
    (B : Finset (Fin d)) :
    ∑ i, cutSpectrum W B i ^ 2 = sqF W := by
  have h := cutSpectrum_tail hR W B 0
  rw [(cutError_minimum 0 W B).unique (best_approximation (flat B W) 0)] at h
  simp only [Nat.zero_le,filter_true,singularValue_sq] at h
  rw [h]
  let A := flat B W
  obtain ⟨Q,_,hQ,hM⟩ := singular_basis A
  have hQ' : (Qᴴ)ᴴ * Qᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose,hQ]
  have he : matrixSqF A = sqF W := (sqF_eq_sum_flat B W).symm
  rw [← he,← matrixSqF_frame Qᴴ hQ']
  exact sum_congr rfl fun i _ => (diagonal_row_energy _ hM i).symm

private theorem tail_succ {m : ℕ} (f : Fin m → ℝ) (i : Fin m) :
    (∑ j with i.val ≤ j.val, f j) =
      f i + ∑ j with i.val + 1 ≤ j.val, f j := by
  let s := univ.filter fun j : Fin m => i.val ≤ j.val
  have hi : i ∈ s := by simp [s]
  have he : s.erase i = univ.filter fun j : Fin m => i.val + 1 ≤ j.val := by
    ext j
    simp only [s,mem_erase,mem_filter,mem_univ,true_and]
    omega
  have h := add_sum_erase s f hi
  rw [he] at h
  exact h.symm

theorem cutSpectrum_sq (hR : 1 ≤ R) (W : Arr F (fun _ : Fin d => R))
    (B : Finset (Fin d)) (i : Fin (R^d)) :
    cutSpectrum W B i ^ 2 = cutError i.val W B ^ 2 - cutError (i.val+1) W B ^ 2 := by
  rw [eq_sub_iff_add_eq,← cutSpectrum_tail hR,← cutSpectrum_tail hR]
  exact (tail_succ (fun j => cutSpectrum W B j ^ 2) i).symm


theorem cutSpectrum_empty (hR : 1 ≤ R) (W : Arr F (fun _ : Fin d => R)) :
    ∃ i, cutSpectrum W ∅ i = √(sqF W) := by
  let i : Fin (R^d) := ⟨0,one_le_pow₀ hR⟩
  have h₀ : cutError 0 W ∅ ^ 2 = sqF W := by
    simpa using (cutSpectrum_tail hR W ∅ 0).symm.trans
      (by simpa using cutSpectrum_mass hR W ∅)
  have he := cutSpectrum_sq hR W ∅ i
  change cutSpectrum W ∅ i ^ 2 = cutError 0 W ∅ ^ 2 - cutError 1 W ∅ ^ 2 at he
  rw [h₀,cutError_empty W (by decide : 1 ≤ 1)] at he
  refine ⟨i,?_⟩
  rw [← Real.sqrt_sq (cutSpectrum_nonneg W ∅ i),he]
  simp

theorem cutError_compl {m : Fin d → ℕ} (n : ℕ) (X : Arr F m)
    (B : Finset (Fin d)) : cutError n X Bᶜ = cutError n X B := by
  apply le_antisymm
  · apply le_of_sq_le_sq _ (cutError_nonneg _ _ _)
    obtain ⟨Y,hY,he⟩ := (cutBudget_iff (n := n) (X := X) (S := B)).mpr le_rfl
    exact cutBudget_iff.mp ⟨Y,(rank_flat_compl B Y).trans_le hY,he⟩
  apply le_of_sq_le_sq _ (cutError_nonneg _ _ _)
  obtain ⟨Y,hY,he⟩ := (cutBudget_iff (n := n) (X := X) (S := Bᶜ)).mpr le_rfl
  exact cutBudget_iff.mp ⟨Y,(rank_flat_compl B Y).symm.trans_le hY,he⟩

theorem cutSpectrum_compl (hR : 1 ≤ R) (W : Arr F (fun _ : Fin d => R))
    (B : Finset (Fin d)) : cutSpectrum W Bᶜ = cutSpectrum W B := by
  funext i
  have h : cutSpectrum W Bᶜ i ^ 2 = cutSpectrum W B i ^ 2 := by
    rw [cutSpectrum_sq hR,cutSpectrum_sq hR,cutError_compl,cutError_compl]
  rw [← Real.sqrt_sq (cutSpectrum_nonneg W Bᶜ i),h,Real.sqrt_sq (cutSpectrum_nonneg W B i)]

private theorem matrixSqF_reindex_rows {I J U : Type} [Fintype I] [Fintype J] [Fintype U]
    (e : U ≃ I) (M : Matrix I J F) :
    matrixSqF (M.submatrix e (Equiv.refl _)) = matrixSqF M :=
  e.sum_comp (fun i => ∑ j, ‖M i j‖ ^ 2)

/-- Ordered row energies of a diagonal Gram matrix give the exact cut tail.
The row equivalence permits an arbitrary initial indexing of the flattening. -/
theorem cutError_diagonal_rows {m : Fin d → ℕ} (X : Arr F m) (B : Finset (Fin d))
    {r : ℕ} (e : Fin r ≃ Coord m B) {w : Fin r → ℝ} (hw : Antitone w)
    (hdiag : let M := (flat B X).submatrix e (Equiv.refl _)
      M * Mᴴ = diagonal (fun i => (w i : F))) (k : ℕ) :
    cutError k X B ^ 2 = ∑ i with k ≤ i.val, w i := by
  let M := (flat B X).submatrix e (Equiv.refl _)
  apply le_antisymm
  · obtain ⟨Y,hy,he⟩ := diagonal_tail_witness k M hdiag
    let Z := Y.submatrix e.symm (Equiv.refl _)
    have hz : Z.rank ≤ k := (Matrix.rank_submatrix Y e.symm (Equiv.refl _)).trans_le hy
    have hid : (flat B X - Z).submatrix e (Equiv.refl _) = M - Y := by
      ext i j
      simp [Z,M]
    apply (cutError_minimum k X B).2
    refine ⟨Z,hz,?_⟩
    rw [← matrixSqF_reindex_rows e,hid,he]
  obtain ⟨Y,hy,he⟩ := (cutError_minimum k X B).1
  let Z := Y.submatrix e (Equiv.refl _)
  have hz : Z.rank ≤ k := (Matrix.rank_submatrix Y e (Equiv.refl _)).trans_le hy
  refine (diagonal_tail_le M hdiag hw Z hz).trans_eq ?_
  rw [← he,← matrixSqF_reindex_rows e]
  rfl

/-- Spectrum of an ordered diagonal row Gram matrix, with zeros beyond
the number of rows. The proof subtracts consecutive minimum tail costs. -/
theorem cutSpectrum_diagonal (hR : 1 ≤ R) (W : Arr F (fun _ : Fin d => R))
    (B : Finset (Fin d)) {r : ℕ} (e : Fin r ≃ Coord (fun _ => R) B)
    {w : Fin r → ℝ} (hw : Antitone w)
    (hdiag : let M := (flat B W).submatrix e (Equiv.refl _)
      M * Mᴴ = diagonal (fun i => (w i : F))) (i : Fin (R^d)) :
    cutSpectrum W B i = if hi : i.val < r then √(w ⟨i.val,hi⟩) else 0 := by
  by_cases hi : i.val < r
  · rw [dite_eq_left hi,← Real.sqrt_sq (cutSpectrum_nonneg W B i),cutSpectrum_sq hR,
      cutError_diagonal_rows W B e hw hdiag,cutError_diagonal_rows W B e hw hdiag]
    apply congrArg Real.sqrt
    rw [sub_eq_iff_eq_add]
    exact tail_succ w ⟨i.val,hi⟩
  have hc := Fintype.card_congr e
  rw [Fintype.card_fin] at hc
  rw [dite_eq_right hi,cutSpectrum,singularValue,dite_eq_right (by rwa [← hc])]

/-- The tail set used for the entropy bound on the complement of a test. -/
theorem cutSpectrum_tail_set (hR : 1 ≤ R) (W : Arr F (fun _ : Fin d => R))
    (B : Finset (Fin d)) (n : ℕ) :
    ∃ t : Finset (Fin (R^d)), t.card ≤ n ∧
      ∑ i ∈ tᶜ, cutSpectrum W Bᶜ i ^ 2 = cutError n W B ^ 2 := by
  let t := univ.filter fun i : Fin (R^d) => i.val < n
  have he : tᶜ = univ.filter fun i : Fin (R^d) => n ≤ i.val := by
    ext i
    simp [t]
  refine ⟨t,?_,?_⟩
  · rw [← card_range n]
    apply card_le_card_of_injOn Fin.val
    · exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
    exact Fin.val_injective.injOn
  rw [he,cutSpectrum_compl hR,cutSpectrum_tail hR]

/-- Once the rows have been capped on S, the maximal value on the
complement is attained at least n+1 times. -/
theorem cutSpectrum_capped (hR : 1 ≤ R) (W : Arr F (fun _ : Fin d => R))
    (S : Finset (Fin d)) {n : ℕ} (ht : 0 < cutError n W S)
    (Y : Arr F (fun _ : Fin d => R))
    (e : Fin (Fintype.card (Coord (fun _ : Fin d => R) S)) ≃ Coord (fun _ => R) S)
    (hdiag : let M := (flat S Y).submatrix e (Equiv.refl _)
      let s := singularValue (flat S W) n
      M * Mᴴ = diagonal (fun i => ((min (singularSq (flat S W) i) (s^2) : ℝ) : F))) :
    let s := singularValue (flat S W) n
    (∀ i, cutSpectrum Y Sᶜ i ≤ s) ∧
      ∃ t : Finset (Fin (R^d)), n + 1 ≤ t.card ∧ ∀ i ∈ t, cutSpectrum Y Sᶜ i = s := by
  let r := Fintype.card (Coord (fun _ : Fin d => R) S)
  have hn : n < r := by
    by_contra! h
    have h₀ : cutError n W S ^ 2 ≤ 0 := cutBudget_iff.mp
      ⟨W,(flat S W).rank_le_card_height.trans h,by simp [sqF]⟩
    exact (pow_pos ht 2).not_ge h₀
  let A := flat S W
  let s := singularValue A n
  have hs := singularValue_nonneg A n
  let w := fun i : Fin r => min (singularSq A i) (s^2)
  have hw : Antitone w := fun _ _ h => min_le_min (singularSq_antitone A h) le_rfl
  have hq := cutSpectrum_diagonal hR Y S e hw hdiag
  dsimp only
  rw [cutSpectrum_compl hR]
  constructor
  · intro i
    rw [hq i]
    split
    · exact Real.sqrt_le_iff.mpr ⟨hs,min_le_right _ _⟩
    exact hs
  let a : Fin (R^d) := ⟨n, hn.trans_le (card_uniform_coord_le hR S)⟩
  refine ⟨Iic a,?_,?_⟩
  · rw [Fin.card_Iic]
  intro i hi
  have hi' : i.val ≤ n := (show i ≤ a from mem_Iic.mp hi)
  have hil : i.val < r := hi'.trans_lt hn
  have he : s^2 ≤ singularSq A ⟨i.val,hil⟩ := by
    change singularValue A (⟨n,hn⟩ : Fin r).val ^ 2 ≤ _
    rw [singularValue_sq]
    exact singularSq_antitone A hi'
  rw [hq i,dite_eq_left hil]
  change √(min (singularSq A ⟨i.val,hil⟩) (s^2)) = s
  rw [min_eq_right he,Real.sqrt_sq hs]

end SimApprox
end
end

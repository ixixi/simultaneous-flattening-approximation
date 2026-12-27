module

public import SimApprox.Core.ExactRank
public import SimApprox.Scale.Bounds

/-! # Two-sided linear readout at a cut

Read the two families of words on opposite sides of a cut. A further
functional on the column side may act on an arbitrarily large block.
All estimates are for coordinate sums of squares.
-/

@[expose] public section
noncomputable section
namespace SimApprox

variable {K ι κ ν β γ ω τ : Type}

section Frobenius
variable [NormedField K] [Fintype ι] [Fintype κ] [Fintype ν]

/-- Squared Frobenius norm of an arbitrary rectangular matrix. -/
def matrixSqF (M : Matrix ι κ K) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

theorem matrixSqF_nonneg (M : Matrix ι κ K) : 0 ≤ matrixSqF M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem matrixSqF_transpose (M : Matrix ι κ K) :
    matrixSqF M.transpose = matrixSqF M := Finset.sum_comm

theorem matrixSqF_mul_le (M : Matrix ι κ K) (N : Matrix κ ν K) :
    matrixSqF (M * N) ≤ matrixSqF M * matrixSqF N := by
  rw [← matrixSqF_transpose N]
  unfold matrixSqF
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Matrix.mul_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul, Matrix.transpose_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem matrixSqF_sub_le (M N A : Matrix ι κ K) :
    matrixSqF (M - A) ≤ 2 * (matrixSqF (M - N) + matrixSqF (N - A)) := by
  unfold matrixSqF
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  simp only [Matrix.sub_apply]
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (show ‖M i j - A i j‖ ≤ ‖M i j - N i j‖ + ‖N i j - A i j‖ from
      by simpa using norm_add_le (M i j - N i j) (N i j - A i j)) 2).trans add_sq_le

theorem matrixSqF_reindex [Fintype β] [Fintype γ] (e : β ≃ ι) (f : γ ≃ κ)
    (M : Matrix ι κ K) : matrixSqF (M.submatrix e f) = matrixSqF M := by
  unfold matrixSqF
  simp only [Matrix.submatrix_apply]
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ => f.sum_comp (fun j => ‖M (e i) j‖ ^ 2)

private theorem matrixSqF_blocks [Fintype β] [Fintype γ]
    (M : Matrix (β × ι) (γ × κ) K) :
    matrixSqF M = ∑ b, ∑ c, matrixSqF (M.submatrix (Prod.mk b) (Prod.mk c)) := by
  simp only [matrixSqF, Fintype.sum_prod_type, Matrix.submatrix_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Frobenius

section Readout

variable [Fintype ι] [Fintype κ]

/-- Read out a row family F and a column family G at fixed exceptional coordinates. -/
def readoutMatrix [Field K] (F : Matrix ω ι K) (G : Matrix τ κ K)
    (M : Matrix (β × ι) (γ × κ) K) : Matrix (β × ω) (γ × τ) K :=
  Matrix.of fun p q =>
    (F * M.submatrix (Prod.mk p.1) (Prod.mk q.1) * G.transpose) p.2 q.2

theorem readout_apply [Field K] (F : Matrix ω ι K) (G : Matrix τ κ K)
    (M : Matrix (β × ι) (γ × κ) K) (p : β × ω) (q : γ × τ) :
    readoutMatrix F G M p q = ∑ i, ∑ j, F p.2 i * M (p.1, i) (q.1, j) * G q.2 j := by
  simp only [readoutMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

variable [Fintype β] [Fintype γ]

theorem readout_eq_mul [Field K] [DecidableEq β] [DecidableEq γ]
    (F : Matrix ω ι K) (G : Matrix τ κ K) (M : Matrix (β × ι) (γ × κ) K) :
    readoutMatrix F G M =
      wordMap Prod.fst (fun p : β × ω => F p.2) * M *
      (wordMap Prod.fst (fun q : γ × τ => G q.2)).transpose := by
  apply Matrix.ext
  intro p q
  rw [readout_apply, wordMap_mul_apply]

theorem rank_readout_le [Field K] [Finite τ] (F : Matrix ω ι K) (G : Matrix τ κ K)
    (M : Matrix (β × ι) (γ × κ) K) : (readoutMatrix F G M).rank ≤ M.rank := by
  classical
  rw [readout_eq_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem readout_sub [Field K] (F : Matrix ω ι K) (G : Matrix τ κ K)
    (M N : Matrix (β × ι) (γ × κ) K) :
    readoutMatrix F G (M - N) = readoutMatrix F G M - readoutMatrix F G N := by
  classical
  rw [readout_eq_mul, readout_eq_mul, readout_eq_mul, Matrix.mul_sub, Matrix.sub_mul]

/-- No multiplicity factor from β or γ appears in the bound. -/
theorem matrixSqF_readout_le [NormedField K] [Fintype ω] [Fintype τ]
    (F : Matrix ω ι K) (G : Matrix τ κ K) (M : Matrix (β × ι) (γ × κ) K) :
    matrixSqF (readoutMatrix F G M) ≤ matrixSqF M * (matrixSqF F * matrixSqF G) := by
  rw [matrixSqF_blocks, matrixSqF_blocks M, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro b _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c _
  let A := M.submatrix (Prod.mk b) (Prod.mk c)
  change matrixSqF (F * A * G.transpose) ≤ matrixSqF A * (matrixSqF F * matrixSqF G)
  refine (matrixSqF_mul_le _ _).trans ?_
  rw [matrixSqF_transpose, ← mul_assoc, mul_comm (matrixSqF A)]
  exact mul_le_mul_of_nonneg_right (matrixSqF_mul_le _ _) (matrixSqF_nonneg _)

end Readout

/-- Include the single additional functional f on the entire residual block. -/
def withFunctional [Mul K] (G : Matrix ω κ K) (f : ν → K) : Matrix ω (κ × ν) K :=
  Matrix.of fun w j => G w j.1 * f j.2

theorem matrixSqF_withFunctional [NormedField K] [Fintype ω] [Fintype κ] [Fintype ν]
    (G : Matrix ω κ K) (f : ν → K) :
    matrixSqF (withFunctional G f) = matrixSqF G * ∑ a, ‖f a‖ ^ 2 := by
  simp only [matrixSqF, withFunctional, Matrix.of_apply, Fintype.sum_prod_type,
    norm_mul, mul_pow, Finset.sum_mul]
  simp only [Finset.mul_sum]

variable {d : ℕ} {m : Fin d → ℕ}

section Cut
variable [NormedField K] [Fintype ι] [Fintype κ] [Fintype ν]
    (U : Finset (Fin d)) (e : Coord m U ≃ β × ι) (g : Coord m Uᶜ ≃ γ × κ × ν)
    (F : Matrix ω ι K) (G : Matrix τ κ K) (f : ν → K)

/-- Read one tensor cut after reindexing. The maps F and G may have different targets. -/
def readoutCut (X : Arr K m) : Matrix (β × ω) (γ × τ) K :=
  readoutMatrix F (withFunctional G f) ((flat U X).submatrix e.symm g.symm)

theorem readoutCut_apply (X : Arr K m) (p : β × ω) (q : γ × τ) :
    readoutCut U e g F G f X p q =
    ∑ i, ∑ j, ∑ k, F p.2 i * flat U X (e.symm (p.1, i)) (g.symm (q.1, j, k)) *
      (G q.2 j * f k) := by
  simp only [readoutCut, readout_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    withFunctional, Matrix.of_apply]

variable [Fintype β] [Fintype γ] [Fintype τ]

theorem rank_readoutCut_le (X : Arr K m) :
    (readoutCut U e g F G f X).rank ≤ (flat U X).rank :=
  (rank_readout_le _ _ _).trans_eq ((flat U X).rank_submatrix e.symm g.symm)

variable [Fintype ω]

theorem readoutCut_error (X Z : Arr K m) :
    matrixSqF (readoutCut U e g F G f X - readoutCut U e g F G f Z) ≤
      sqF (X - Z) * (matrixSqF F * (matrixSqF G * ∑ k, ‖f k‖ ^ 2)) := by
  unfold readoutCut
  rw [← readout_sub]
  change matrixSqF (readoutMatrix F (withFunctional G f)
    ((flat U X - flat U Z).submatrix e.symm g.symm)) ≤ _
  refine (matrixSqF_readout_le _ _ _).trans_eq ?_
  rw [matrixSqF_reindex, matrixSqF_withFunctional, sqF_sub_eq_sum_flat U]
  rfl

/-- Transfer a cutwise witness to a target matrix A. The first term is the
remaining discrepancy between A and the actual readout of X. -/
theorem readoutCut_approx {X : Arr K m} {n : ℕ} {η : ℝ} (hX : Cutwise n X η)
    (A : Matrix (β × ω) (γ × τ) K) :
    ∃ M : Matrix (β × ω) (γ × τ) K, M.rank ≤ n ∧
      matrixSqF (A - M) ≤ 2 * (matrixSqF (A - readoutCut U e g F G f X) +
        η * (matrixSqF F * (matrixSqF G * ∑ k, ‖f k‖ ^ 2))) := by
  obtain ⟨Z, hr, he⟩ := hX U
  refine ⟨readoutCut U e g F G f Z, (rank_readoutCut_le U e g F G f Z).trans hr, ?_⟩
  refine (matrixSqF_sub_le _ (readoutCut U e g F G f X) _).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
    ((readoutCut_error U e g F G f X Z).trans (mul_le_mul_of_nonneg_right he ?_))) zero_le_two
  exact mul_nonneg (matrixSqF_nonneg _) (mul_nonneg (matrixSqF_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end Cut

section Groups
variable {D S G₁ G₂ : Finset (Fin d)} (m : Fin d → ℕ)
    (hS : S ⊆ D) (h₁ : G₁ ⊆ Dᶜ) (h₂ : G₂ ⊆ Dᶜ) (hd : Disjoint G₁ G₂)

/-- Split the row index into exceptional coordinates and the first group. -/
def readoutRows : Coord m (S ∪ G₁) ≃ Coord m S × Coord m G₁ :=
  splitUnion m (Finset.disjoint_left.mpr fun _ hs h => Finset.mem_compl.mp (h₁ h) (hS hs))

include hS h₁ h₂ hd in
theorem readout_column_partition :
    (S ∪ G₁)ᶜ = (D \ S) ∪ (G₂ ∪ (Dᶜ \ (G₁ ∪ G₂))) := by
  ext i
  constructor
  · intro hi
    have h := Finset.mem_compl.mp hi
    have hs : i ∉ S := fun hs => h (Finset.mem_union.mpr (.inl hs))
    have hg : i ∉ G₁ := fun hg => h (Finset.mem_union.mpr (.inr hg))
    by_cases hiD : i ∈ D
    · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨hiD, hs⟩))
    · by_cases hi₂ : i ∈ G₂
      · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl hi₂)))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr
          (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hiD, by simp [hg, hi₂]⟩))))
  · intro hi
    apply Finset.mem_compl.mpr
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨hiD, hs⟩ := Finset.mem_sdiff.mp h
      have hg : i ∉ G₁ := fun hg => Finset.mem_compl.mp (h₁ hg) hiD
      simp [hs, hg]
    · rcases Finset.mem_union.mp h with hi₂ | h
      · have hs : i ∉ S := fun hs => Finset.mem_compl.mp (h₂ hi₂) (hS hs)
        have hg := Finset.disjoint_left.mp hd.symm hi₂
        simp [hs, hg]
      · obtain ⟨hiD, hg⟩ := Finset.mem_sdiff.mp h
        have hs : i ∉ S := fun hs => Finset.mem_compl.mp hiD (hS hs)
        have hg₁ : i ∉ G₁ := fun hm => hg (Finset.mem_union.mpr (.inl hm))
        simp [hs, hg₁]

/-- Split the columns into exceptional coordinates, the second group and the residual block. -/
def readoutCols : Coord m (S ∪ G₁)ᶜ ≃
    Coord m (D \ S) × Coord m G₂ × Coord m (Dᶜ \ (G₁ ∪ G₂)) :=
  let h : Disjoint (D \ S) (G₂ ∪ (Dᶜ \ (G₁ ∪ G₂))) :=
    Finset.disjoint_left.mpr fun _ hi hj =>
      Finset.mem_compl.mp ((Finset.mem_union.mp hj).elim (fun hx => h₂ hx)
        (fun hx => (Finset.mem_sdiff.mp hx).1)) (Finset.mem_sdiff.mp hi).1
  let h' : Disjoint G₂ (Dᶜ \ (G₁ ∪ G₂)) :=
    Finset.disjoint_of_subset_left Finset.subset_union_right Finset.disjoint_sdiff
  (coordCongr m (readout_column_partition hS h₁ h₂ hd)).trans
    ((splitUnion m h).trans (Equiv.prodCongr (Equiv.refl _) (splitUnion m h')))

theorem readoutRows_split (a : FullIdx m) :
    readoutRows m hS h₁ (split_equiv m (S ∪ G₁) a).1 =
      ((split_equiv m S a).1, (split_equiv m G₁ a).1) := rfl

theorem readoutCols_split (a : FullIdx m) :
    readoutCols m hS h₁ h₂ hd (split_equiv m (S ∪ G₁) a).2 =
      ((split_equiv m (D \ S) a).1, (split_equiv m G₂ a).1,
        (split_equiv m (Dᶜ \ (G₁ ∪ G₂)) a).1) := rfl

end Groups

/-- Apply one coefficient functional linearly to a family of matrices. -/
def contractMatrices [Field K] [Fintype ι] {r : ℕ} (f : ι → K)
    (A : ι → Matrix (Fin r) (Fin r) K) : Matrix (Fin r) (Fin r) K :=
  ∑ i, f i • A i

private theorem contract_three [Field K] [Fintype ι] [Fintype κ] [Fintype ν] {r : ℕ}
    (x y : Fin r → K) (u : ι → K) (v : κ → K) (f : ν → K)
    (A : ι → Matrix (Fin r) (Fin r) K) (B : κ → Matrix (Fin r) (Fin r) K)
    (Z : ν → Matrix (Fin r) (Fin r) K) :
    (∑ i, ∑ j, ∑ k, u i * dotProduct x ((A i * B j * Z k).mulVec y) * (v j * f k)) =
      dotProduct x ((contractMatrices u A * contractMatrices v B *
        contractMatrices f Z).mulVec y) := by
  unfold contractMatrices
  rw [Matrix.sum_mul (M := ∑ j, v j • B j), Matrix.sum_mul]
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, Finset.mul_sum,
    Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ac_rfl

section Core
variable [NormedField K] {α : Type} {r : ℕ}
    {P E S G₁ G₂ : Finset (Fin d)} (hS : S ⊆ P ∪ E)
    (h₁ : G₁ ⊆ (P ∪ E)ᶜ) (h₂ : G₂ ⊆ (P ∪ E)ᶜ) (hd : Disjoint G₁ G₂)
    (F : Matrix (Word α (r ^ 2)) (Coord m G₁) K)
    (G : Matrix (Word α (r ^ 2)) (Coord m G₂) K)
    (f : Coord m ((P ∪ E)ᶜ \ (G₁ ∪ G₂)) → K)

/-- The actual readout in the index format of equation (12). -/
def wordReadout (X : Arr K m) :
    Matrix (Coord m S × Word α (r ^ 2))
      (Coord m ((P ∪ E) \ S) × Word α (r ^ 2)) K :=
  readoutCut (S ∪ G₁) (readoutRows m hS h₁) (readoutCols m hS h₁ h₂ hd) F G f X

/-- In a product model the three disjoint contractions act on their own
matrix families in the specified order. This identity does not use commutation. -/
theorem wordReadout_entry
    (C : Matrix (Coord m E) (Fin r) K) (L : Matrix (Coord m P) (Fin r) K)
    (B₁ : Coord m G₁ → Matrix (Fin r) (Fin r) K)
    (B₂ : Coord m G₂ → Matrix (Fin r) (Fin r) K)
    (B₀ : Coord m ((P ∪ E)ᶜ \ (G₁ ∪ G₂)) → Matrix (Fin r) (Fin r) K)
    {X : Arr K m}
    (hX : ∀ a, X a = dotProduct (C (split_equiv m E a).1)
      ((B₁ (split_equiv m G₁ a).1 * B₂ (split_equiv m G₂ a).1 *
        B₀ (split_equiv m ((P ∪ E)ᶜ \ (G₁ ∪ G₂)) a).1).mulVec (L (split_equiv m P a).1)))
    (x : Coord m S) (y : Coord m ((P ∪ E) \ S)) (w t : Word α (r ^ 2)) :
    wordReadout hS h₁ h₂ hd F G f X (x, w) (y, t) =
      dotProduct (C (coreCoord Finset.subset_union_right x y))
        ((contractMatrices (F w) B₁ * contractMatrices (G t) B₂ *
          contractMatrices f B₀).mulVec (L (coreCoord Finset.subset_union_left x y))) := by
  rw [wordReadout, readoutCut_apply, ← contract_three]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  let e := readoutRows m hS h₁
  let g := readoutCols m hS h₁ h₂ hd
  obtain ⟨a, ha⟩ := ((split_equiv m (S ∪ G₁)).trans (Equiv.prodCongr e g)).surjective
    ((x, i), (y, j, k))
  have hr : e (split_equiv m (S ∪ G₁) a).1 = (x, i) := congrArg Prod.fst ha
  have hc : g (split_equiv m (S ∪ G₁) a).2 = (y, j, k) := congrArg Prod.snd ha
  have hr' := (readoutRows_split m hS h₁ a).symm.trans hr
  have hc' := (readoutCols_split m hS h₁ h₂ hd a).symm.trans hc
  have he : e.symm (x, i) = (split_equiv m (S ∪ G₁) a).1 := by
    rw [← hr, Equiv.symm_apply_apply]
  have hg : g.symm (y, j, k) = (split_equiv m (S ∪ G₁) a).2 := by
    rw [← hc, Equiv.symm_apply_apply]
  dsimp only
  rw [he, hg, flat_apply_split, hX]
  obtain ⟨hx, hi⟩ := Prod.mk.inj hr'
  obtain ⟨hy, hjk⟩ := Prod.mk.inj hc'
  obtain ⟨hj, hk⟩ := Prod.mk.inj hjk
  rw [← hx, ← hy, ← hi, ← hj, ← hk, coreCoord_split, coreCoord_split]

/-- The target of the preceding entry formula when the two contracted
families are replaced by their ideal word evaluations. The factor D₁ D₂ Z
can then be absorbed into C, leaving the kernel of equation (12). -/
theorem coreMatrix_absorb (T : α → Matrix (Fin r) (Fin r) K)
    (hT : ∀ i j, Commute (T i) (T j))
    (C : Matrix (Coord m E) (Fin r) K) (L : Matrix (Coord m P) (Fin r) K)
    (D₁ D₂ Z : Matrix (Fin r) (Fin r) K) (hD : D₂ ∈ Algebra.adjoin K (Set.range T))
    (hZ : Z ∈ Algebra.adjoin K (Set.range T))
    (x : Coord m S) (y : Coord m ((P ∪ E) \ S)) (w t : Word α (r ^ 2)) :
    coreMatrix T (C * (D₁ * D₂ * Z)) L S (x, w) (y, t) =
      dotProduct (C (coreCoord Finset.subset_union_right x y))
        (((D₁ * wordEval T w) * (D₂ * wordEval T t) * Z).mulVec
          (L (coreCoord Finset.subset_union_left x y))) := by
  let _ := comm_adjoin T hT
  have hw (u : Word α (r ^ 2)) : wordEval T u ∈ Algebra.adjoin K (Set.range T) :=
    (words_span T).le (Submodule.subset_span (Set.mem_range_self u))
  have hprod : (D₁ * wordEval T w) * (D₂ * wordEval T t) * Z =
      D₁ * D₂ * Z * (wordEval T w * wordEval T t) := by
    calc
      _ = D₁ * ((wordEval T w * D₂) * wordEval T t) * Z := by simp only [mul_assoc]
      _ = D₁ * D₂ * ((wordEval T w * wordEval T t) * Z) := by
        rw [setLike_mul_comm (hw w) hD]
        simp only [mul_assoc]
      _ = _ := by
        rw [setLike_mul_comm (Subalgebra.mul_mem _ (hw w) (hw t)) hZ, ← mul_assoc (D₁ * D₂) Z]
  rw [hprod, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  rfl

/-- With a unit functional on the residual block only the two word families
enter the error multiplier. Control of the first term uses the approximate
word evaluations and the identification of the absorbed core. -/
theorem core_readout_approx [Fintype α] (T : α → Matrix (Fin r) (Fin r) K)
    (C : Matrix (Coord m E) (Fin r) K) (L : Matrix (Coord m P) (Fin r) K)
    {X : Arr K m} {η : ℝ} (hX : Cutwise r X η) (hf : ∑ k, ‖f k‖ ^ 2 = 1) :
    ∃ M : Matrix (Coord m S × Word α (r ^ 2))
      (Coord m ((P ∪ E) \ S) × Word α (r ^ 2)) K, M.rank ≤ r ∧
      matrixSqF (coreMatrix T C L S - M) ≤
        2 * (matrixSqF (coreMatrix T C L S - wordReadout hS h₁ h₂ hd F G f X) +
          η * (matrixSqF F * matrixSqF G)) := by
  simpa only [wordReadout, hf, mul_one] using readoutCut_approx (S ∪ G₁)
    (readoutRows m hS h₁) (readoutCols m hS h₁ h₂ hd) F G f hX (coreMatrix T C L S)

end Core

/-- Select witnesses from the preceding pointwise estimate along a sequence.
The two index types and all underlying tensor dimensions may vary. -/
theorem readout_small [NormedField K] {I J : ℕ → Type}
    [∀ j, Fintype (I j)] [∀ j, Fintype (J j)] {n : ℕ}
    (A : (j : ℕ) → Matrix (I j) (J j) K)
    {ρ δ η u v : ℕ → ℝ} (hρ : IsScale ρ) (hδ : Small ρ δ) (hη : Small ρ η)
    (hu : Moderate ρ u) (hv : Moderate ρ v)
    (h : ∀ j, ∃ M : Matrix (I j) (J j) K, M.rank ≤ n ∧
      matrixSqF (A j - M) ≤ 2 * (δ j + η j * (u j * v j))) :
    ∃ M : (j : ℕ) → Matrix (I j) (J j) K, (∀ j, (M j).rank ≤ n) ∧
      Small ρ (fun j => matrixSqF (A j - M j)) := by
  choose M hr he using h
  refine ⟨M, hr, ?_⟩
  have hb := hδ.add (hη.mul_moderate (hu.mul hv hρ) hρ) hρ
  refine (hb.mul_moderate (moderate_const hρ 2) hρ).mono (Filter.Eventually.of_forall ?_)
  intro j
  rw [abs_of_nonneg (matrixSqF_nonneg _), mul_comm _ (2 : ℝ)]
  exact (he j).trans (le_abs_self _)

end SimApprox
end
end

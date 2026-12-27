module

public import SimApprox.Core.Readout
public import SimApprox.Extract.Repeated

/-! # Reading a bounded word from separate groups of sites

At each occupied position choose one of the pivots of that group. Different
choices can select the same physical coordinate, so the functional adds all
their coefficients. Products keep the order of the word, even for matrices.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Finset Matrix

variable {F ι α : Type} {r s l : ℕ}

private theorem ordered_prod_sum {R : Type} [Semiring R] [Fintype ι] (n : ℕ)
    (f : Fin n → ι → R) :
    (List.ofFn fun i => ∑ a, f i a).prod =
      ∑ u : Fin n → ι, (List.ofFn fun i => f i (u i)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ι)).sum_comp,Fintype.sum_prod_type,
      List.ofFn_succ,List.prod_cons,ih (fun i => f i.succ),Finset.sum_mul]
    apply sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro u _
    simp only [Fin.consEquiv_apply,List.ofFn_succ,List.prod_cons,Fin.cons_zero,Fin.cons_succ]

variable [NormedField F]

private theorem ordered_prod_smul (n : ℕ) (c : Fin n → F)
    (Y : Fin n → Matrix (Fin r) (Fin r) F) :
    (List.ofFn fun i => c i • Y i).prod = (∏ i, c i) • (List.ofFn Y).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,List.ofFn_succ,List.prod_cons,
      Fin.prod_univ_succ,ih (fun i => c i.succ) (fun i => Y i.succ)]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]

/-- For each position one pivot is chosen in that group. Unused sites
supply the product D of the local normalizing matrices. -/
def ReadsGroups (B : ι → Matrix (Fin r) (Fin r) F) (D : Matrix (Fin r) (Fin r) F)
    (Y : Fin s → Fin l → Matrix (Fin r) (Fin r) F) : Prop :=
  ∀ (n : ℕ) (hn : n ≤ s) (u : Fin n → Fin l), ∃ a,
    B a = D * (List.ofFn fun i => Y (Fin.castLE hn i) (u i)).prod

/-- Read one generator from the indicated group. -/
def readLetter (Y : Fin s → Fin l → Matrix (Fin r) (Fin r) F)
    (c : Fin s → α → Fin l → F) (b : Fin s) (a : α) :=
  ∑ i, c b a i • Y b i

/-- The product of group-dependent letter estimates, in word order. -/
def readProduct (R : Fin s → α → Matrix (Fin r) (Fin r) F) (w : Word α s) :=
  (List.ofFn fun i => R (Fin.castLE (Nat.le_of_lt_succ w.1.isLt) i) (w.2 i)).prod

theorem readProduct_constant (T : α → Matrix (Fin r) (Fin r) F) (w : Word α s) :
    readProduct (fun _ => T) w = wordEval T w := by
  rw [wordEval,List.map_ofFn]
  rfl

variable {B : ι → Matrix (Fin r) (Fin r) F} {D : Matrix (Fin r) (Fin r) F}
    {Y : Fin s → Fin l → Matrix (Fin r) (Fin r) F}

def ReadsGroups.select (h : ReadsGroups B D Y) (w : Word α s) (u : Fin w.1.val → Fin l) : ι :=
  (h _ (Nat.le_of_lt_succ w.1.isLt) u).choose

def letterCoeff (c : Fin s → α → Fin l → F) (w : Word α s)
    (u : Fin w.1.val → Fin l) : F :=
  ∏ i, c (Fin.castLE (Nat.le_of_lt_succ w.1.isLt) i) (w.2 i) (u i)

/-- One row per word. Coincident choices add, including on empty groups. -/
def letterRows [DecidableEq ι] (h : ReadsGroups B D Y) (c : Fin s → α → Fin l → F) :
    Matrix (Word α s) ι F :=
  Matrix.of fun w a => ∑ u, if h.select w u = a then letterCoeff c w u else 0

theorem contract_letterRows [Fintype ι] [DecidableEq ι]
    (h : ReadsGroups B D Y) (c : Fin s → α → Fin l → F) (w : Word α s) :
    contractMatrices (letterRows h c w) B = D * readProduct (readLetter Y c) w := by
  let n := w.1.val
  let b := Fin.castLE (Nat.le_of_lt_succ w.1.isLt)
  have he (u : Fin n → Fin l) :
      B (h.select w u) = D * (List.ofFn fun i => Y (b i) (u i)).prod :=
    (h _ (Nat.le_of_lt_succ w.1.isLt) u).choose_spec
  unfold contractMatrices letterRows
  simp only [Matrix.of_apply,Finset.sum_smul,ite_smul,zero_smul]
  rw [Finset.sum_comm,readProduct]
  simp only [Finset.sum_ite_eq,mem_univ,ite_true]
  unfold readLetter
  rw [ordered_prod_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  rw [he,ordered_prod_smul n (fun i => c (b i) (w.2 i) (u i))
    (fun i => Y (b i) (u i)),Matrix.mul_smul]
  rfl


/-- A bound independent of the number of physical coordinates. -/
theorem letterRows_row_bound [Fintype ι] [DecidableEq ι]
    (h : ReadsGroups B D Y) {c : Fin s → α → Fin l → F}
    {C : ℝ} (hC : 1 ≤ C) (hc : ∀ b a i, ‖c b a i‖ ≤ C) (w : Word α s) :
    ∑ a, ‖letterRows h c w a‖ ≤ ((l : ℝ)+1)^s * C^s := by
  have hw : w.1.val ≤ s := Nat.le_of_lt_succ w.1.isLt
  have hc' (u : Fin w.1.val → Fin l) : ‖letterCoeff c w u‖ ≤ C^s := by
    rw [letterCoeff,norm_prod]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hc _ _ _)).trans ?_
    simpa using pow_le_pow_right₀ hC hw
  calc
    _ ≤ ∑ a, ∑ u, ‖if h.select w u = a then letterCoeff c w u else (0:F)‖ :=
      sum_le_sum fun a _ => norm_sum_le _ _
    _ = ∑ u, ‖letterCoeff c w u‖ := by
      rw [sum_comm]
      simp [apply_ite norm]
    _ ≤ ∑ _u : Fin w.1.val → Fin l, C^s := sum_le_sum fun u _ => hc' u
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
      push_cast
      have hl : 1 ≤ (l : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg l)
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (Nat.cast_nonneg l) (le_add_of_nonneg_right zero_le_one) _).trans
        (pow_le_pow_right₀ hl hw)) (pow_nonneg (zero_le_one.trans hC) _)

theorem matrixSqF_letterRows_le [Fintype ι] [DecidableEq ι] [Fintype α]
    (h : ReadsGroups B D Y) {c : Fin s → α → Fin l → F}
    {C : ℝ} (hC : 1 ≤ C) (hc : ∀ b a i, ‖c b a i‖ ≤ C) :
    matrixSqF (letterRows h c) ≤ Fintype.card (Word α s) * (((l : ℝ)+1)^s * C^s)^2 := by
  calc
    _ ≤ ∑ _w : Word α s, (((l : ℝ)+1)^s * C^s)^2 := by
      apply sum_le_sum
      intro w _
      refine (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans ?_
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _)
        (letterRows_row_bound h hC hc w) 2
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ]

theorem moderate_letterRows [Fintype α] {I : ℕ → Type}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    {ρ C : ℕ → ℝ} (hρ : IsScale ρ) (hC : Moderate ρ C) (h₁ : ∀ j, 1 ≤ C j)
    {B : (j : ℕ) → I j → Matrix (Fin r) (Fin r) F} {D : ℕ → Matrix (Fin r) (Fin r) F}
    {Y : ℕ → Fin s → Fin l → Matrix (Fin r) (Fin r) F}
    (h : ∀ j, ReadsGroups (B j) (D j) (Y j))
    (c : ℕ → Fin s → α → Fin l → F) (hc : ∀ j b a i, ‖c j b a i‖ ≤ C j) :
    Moderate ρ (fun j => matrixSqF (letterRows (h j) (c j))) := by
  have hu := (moderate_const hρ (Fintype.card (Word α s))).mul
    (((moderate_const hρ (((l : ℝ)+1)^s)).mul (hC.pow hρ s) hρ).pow hρ 2) hρ
  apply hu.mono hρ
  exact Filter.Eventually.of_forall fun j => by
    rw [abs_of_nonneg (matrixSqF_nonneg _)]
    exact (matrixSqF_letterRows_le (h j) (h₁ j) (hc j)).trans (le_abs_self _)

/-- Read each generator using the coefficients of a different pivot group.
The target v a can be the selected generator from any one fixed group. -/
theorem SpanGroups.readLetter {I J : Type} [DecidableEq I] {t : ℕ}
    {A : J → Matrix (Fin r) (Fin r) F} {site : J → Finset I} {E : Finset I}
    {p : Fin t → Fin l → J} {c : Fin t → J → Fin l → F} {C η : ℝ}
    (h : SpanGroups (generatorColumns A) site E p c C η)
    (σ : Fin s → Fin t) (v : α → J) (hv : ∀ a, Disjoint (site (v a)) E)
    (b : Fin s) (a : α) (x y : Fin r) :
    ‖A (v a) x y - SimApprox.readLetter (fun i j => A (p (σ i) j))
      (fun i z => c (σ i) (v z)) b a x y‖ ≤ η := by
  simpa only [SimApprox.readLetter,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    generatorColumns,Matrix.of_apply,mul_comm] using h.error (σ b) (v a) (hv a) (x,y)


section Core
variable {d : ℕ} {m : Fin d → ℕ} {P E S G₁ G₂ : Finset (Fin d)}
    {B₁ : Coord m G₁ → Matrix (Fin r) (Fin r) F}
    {B₂ : Coord m G₂ → Matrix (Fin r) (Fin r) F}
    {D₁ D₂ : Matrix (Fin r) (Fin r) F}
    {Y₁ Y₂ : Fin (r^2) → Fin l → Matrix (Fin r) (Fin r) F}

/-- The actual entries in Lemma 7.2 after contracting both collections
of groups. The remaining contraction on the third block can be arbitrary. -/
theorem wordReadout_letters (hS : S ⊆ P ∪ E)
    (h₁ : G₁ ⊆ (P ∪ E)ᶜ) (h₂ : G₂ ⊆ (P ∪ E)ᶜ) (hd : Disjoint G₁ G₂)
    (hr₁ : ReadsGroups B₁ D₁ Y₁) (hr₂ : ReadsGroups B₂ D₂ Y₂)
    (c₁ c₂ : Fin (r^2) → α → Fin l → F) (f : Coord m ((P ∪ E)ᶜ \ (G₁ ∪ G₂)) → F)
    (C : Matrix (Coord m E) (Fin r) F) (L : Matrix (Coord m P) (Fin r) F)
    (B₀ : Coord m ((P ∪ E)ᶜ \ (G₁ ∪ G₂)) → Matrix (Fin r) (Fin r) F)
    {X : Arr F m}
    (hX : ∀ a, X a = dotProduct (C (split_equiv m E a).1)
      ((B₁ (split_equiv m G₁ a).1 * B₂ (split_equiv m G₂ a).1 *
        B₀ (split_equiv m ((P ∪ E)ᶜ \ (G₁ ∪ G₂)) a).1).mulVec (L (split_equiv m P a).1)))
    (x : Coord m S) (y : Coord m ((P ∪ E) \ S)) (w t : Word α (r^2)) :
    wordReadout hS h₁ h₂ hd (letterRows hr₁ c₁) (letterRows hr₂ c₂) f X (x,w) (y,t) =
      dotProduct (C (coreCoord Finset.subset_union_right x y))
        (((D₁ * readProduct (readLetter Y₁ c₁) w) * (D₂ * readProduct (readLetter Y₂ c₂) t) *
          contractMatrices f B₀).mulVec (L (coreCoord Finset.subset_union_left x y))) := by
  rw [wordReadout_entry hS h₁ h₂ hd _ _ f C L B₁ B₂ B₀ hX,
    contract_letterRows,contract_letterRows]

end Core

end SimApprox
end
end

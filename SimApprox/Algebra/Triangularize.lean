module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Simultaneous unitary triangularization

A common eigenvector gives an invariant first line. In an orthonormal
basis starting with that vector, the lower right blocks still commute,
so the remaining coordinates can be treated inductively. -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {r : ℕ} {κ : Type}

private def trailing (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    Matrix (Fin r) (Fin r) ℂ := A.submatrix Fin.succ Fin.succ

private theorem trailing_mul (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (ha : ∀ i : Fin r, A i.succ 0 = 0) :
    trailing (A * B) = trailing A * trailing B := by
  ext i j
  simp only [trailing, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [Fin.sum_univ_succ, ha, zero_mul, zero_add]

private theorem first_line_mul (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (ha : ∀ i : Fin r, A i.succ 0 = 0) (hb : ∀ i : Fin r, B i.succ 0 = 0) :
    ∀ i : Fin r, (A * B) i.succ 0 = 0 := by
  intro i
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [ha, hb]

private def keepFirst (U : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun a => Fin.cases 0 (fun b => U a b) j) i

private theorem keepFirst_unitary (U : Matrix (Fin r) (Fin r) ℂ) (hu : Uᴴ * U = 1) :
    (keepFirst U)ᴴ * keepFirst U = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [keepFirst]
  · simp [keepFirst, Matrix.one_apply]
    exact fun h => Fin.succ_ne_zero _ h.symm
  · simp [keepFirst]
  · rename_i i j
    simpa [keepFirst, Matrix.mul_apply, Matrix.one_apply] using congrArg (fun A => A i j) hu

private theorem keepFirst_triangular (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (U : Matrix (Fin r) (Fin r) ℂ) (ha : ∀ i : Fin r, A i.succ 0 = 0)
    (hu : (Uᴴ * trailing A * U).BlockTriangular id) :
    ((keepFirst U)ᴴ * A * keepFirst U).BlockTriangular id := by
  have hl : ∀ i : Fin r, (keepFirst U)ᴴ i.succ 0 = 0 := by simp [keepFirst]
  have hr : ∀ i : Fin r, keepFirst U i.succ 0 = 0 := by simp [keepFirst]
  have hlA := first_line_mul _ _ hl ha
  have he : trailing ((keepFirst U)ᴴ * A * keepFirst U) = Uᴴ * trailing A * U := by
    rw [trailing_mul _ _ hlA, trailing_mul _ _ hl]
    rfl
  intro i j hij
  cases i using Fin.cases with
  | zero => exact (Fin.not_lt_zero j hij).elim
  | succ i =>
    cases j using Fin.cases with
    | zero => exact first_line_mul _ _ hlA hr i
    | succ j =>
      rw [← he] at hu
      exact hu (i := i) (j := j) (Fin.succ_lt_succ_iff.mp hij)

private theorem simultaneous_eigenspace {K V : Type} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    (T : κ → Module.End K V) (hc : ∀ a b, Commute (T a) (T b)) (s : Finset κ) :
    ∃ W : Submodule K V, W ≠ ⊥ ∧ (∀ a, ∀ x ∈ W, T a x ∈ W) ∧
      ∀ a ∈ s, ∃ μ : K, ∀ x ∈ W, T a x = μ • x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, top_ne_bot, fun _ _ _ => Submodule.mem_top, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨W, hw, hi, he⟩ := ih
    let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((T a).restrict (hi a))
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hx' : T a x = μ • (x : V) := congrArg Subtype.val hx.apply_eq_smul
    refine ⟨W ⊓ (T a).eigenspace μ, ?_, ?_, ?_⟩
    · exact (Submodule.ne_bot_iff _).mpr ⟨x, ⟨x.property, Module.End.mem_eigenspace_iff.mpr hx'⟩,
        fun h => hx.2 (Subtype.ext h)⟩
    · intro b y hy
      refine ⟨hi b y hy.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
      have h : T a (T b y) = T b (T a y) := congrArg (fun f => f y) (hc a b).eq
      rw [h, Module.End.mem_eigenspace_iff.mp hy.2, map_smul]
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | h
    · exact ⟨μ, fun _ hy => Module.End.mem_eigenspace_iff.mp hy.2⟩
    obtain ⟨ν, hν⟩ := he b h
    exact ⟨ν, fun y hy => hν y hy.1⟩

/-- Any finite commuting family on a nonzero complex coordinate space
admits a common eigenvector. -/
theorem exists_common_eigenvector [Finite κ]
    (T : κ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hc : ∀ a b, Commute (T a) (T b)) :
    ∃ v : Fin (r + 1) → ℂ, v ≠ 0 ∧ ∀ a, ∃ μ : ℂ, (T a).mulVec v = μ • v := by
  let := Fintype.ofFinite κ
  have hcomm (a b) : Commute (T a).mulVecLin (T b).mulVecLin := by
    have he := congrArg Matrix.mulVecLin (hc a b).eq
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul] at he
    exact he
  obtain ⟨W, hw, _, he⟩ := simultaneous_eigenspace (fun a => (T a).mulVecLin) hcomm Finset.univ
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hw
  refine ⟨v, hv0, fun a => ?_⟩
  obtain ⟨μ, hμ⟩ := he a (Finset.mem_univ a)
  exact ⟨μ, hμ v hv⟩

private theorem unitary_first_line [Finite κ]
    (T : κ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hc : ∀ a b, Commute (T a) (T b)) :
    ∃ Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ, Qᴴ * Q = 1 ∧
      ∀ a (i : Fin r), (Qᴴ * T a * Q) i.succ 0 = 0 := by
  obtain ⟨v, hv, he⟩ := exists_common_eigenvector T hc
  let x : EuclideanSpace ℂ (Fin (r + 1)) := WithLp.toLp 2 v
  have hx : x ≠ 0 := fun h => hv ((WithLp.toLp_eq_zero 2).mp h)
  let c := (↑‖x‖ : ℂ)⁻¹
  let w := c • x
  have hw : ‖w‖ = 1 := by
    simp only [w, c, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  let s : Set (Fin (r + 1)) := {0}
  let f : Fin (r + 1) → EuclideanSpace ℂ (Fin (r + 1)) := fun _ => w
  have horth : Orthonormal ℂ (s.domRestrict f) := orthonormal_subsingleton_iff.mpr fun _ => hw
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let Q := Matrix.of fun (i j : Fin (r + 1)) => b j i
  have hQ : Qᴴ * Q = 1 := by
    ext i j
    rw [Matrix.one_apply, ← orthonormal_iff_ite.mp b.orthonormal i j,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  refine ⟨Q, hQ, fun a i => ?_⟩
  obtain ⟨μ, hμ⟩ := he a
  have heig : (T a).mulVec (Q.col 0) = μ • Q.col 0 := by
    change (T a).mulVec (b 0).ofLp = μ • (b 0).ofLp
    rw [hb 0 (Set.mem_singleton _)]
    change (T a).mulVec (c • v) = μ • c • v
    rw [Matrix.mulVec_smul, hμ, smul_comm c μ]
  rw [Matrix.mul_assoc]
  change (Qᴴ.mulVec ((T a).mulVec (Q.col 0))) i.succ = 0
  rw [heig, Matrix.mulVec_smul]
  change μ • ((Qᴴ * Q) i.succ 0) = 0
  simp [hQ]

/-- A single unitary change of basis makes all members of a finite
commuting family of complex square matrices upper triangular. -/
theorem simultaneous_triangularization [Finite κ]
    (T : κ → Matrix (Fin r) (Fin r) ℂ) (hc : ∀ a b, Commute (T a) (T b)) :
    ∃ Q : Matrix (Fin r) (Fin r) ℂ, Qᴴ * Q = 1 ∧
      ∀ a, (Qᴴ * T a * Q).BlockTriangular id := by
  induction r with
  | zero => exact ⟨1, by simp, fun _ i => i.elim0⟩
  | succ r ih =>
    obtain ⟨Q, hQ, hz⟩ := unitary_first_line T hc
    have hQ' : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ
    let A := fun a => Qᴴ * T a * Q
    have hm (a b : κ) : A a * A b = Qᴴ * (T a * T b) * Q := by
      unfold A
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Qᴴ * T a) Q Qᴴ,
        hQ', Matrix.mul_one, Matrix.mul_assoc Qᴴ]
    have hcomm (a b) : Commute (trailing (A a)) (trailing (A b)) := by
      change trailing (A a) * trailing (A b) = trailing (A b) * trailing (A a)
      rw [← trailing_mul _ _ (hz a), ← trailing_mul _ _ (hz b),
        hm a b, hm b a, (hc a b).eq]
    obtain ⟨U, hu, htri⟩ := ih (fun a => trailing (A a)) hcomm
    refine ⟨Q * keepFirst U, ?_, fun a => ?_⟩
    · rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Qᴴ Q, hQ,
        Matrix.mul_one, keepFirst_unitary U hu]
    rw [Matrix.conjTranspose_mul]
    simpa only [A, Matrix.mul_assoc] using keepFirst_triangular (A a) U (hz a) (htri a)

end SimApprox
end
end

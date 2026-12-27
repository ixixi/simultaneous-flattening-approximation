module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Coordinate statement for simultaneous approximation

The error budget η is a squared Frobenius error. The tensor for one cut
can depend on the cut. The joint witness must be the same for every cut.
-/

@[expose] public section
noncomputable section
namespace SimApprox

variable {d : ℕ}

/-- One index per axis, with dimension m i on axis i. -/
abbrev FullIdx (m : Fin d → ℕ) := (i : Fin d) → Fin (m i)

/-- Multi-indices on a subset of axes, including the empty subset. -/
abbrev Coord (m : Fin d → ℕ) (S : Finset (Fin d)) :=
  (i : {j : Fin d // j ∈ S}) → Fin (m i.val)

/-- A finite array of coefficients in the original scalar field. -/
abbrev Arr (𝕂 : Type) (m : Fin d → ℕ) := FullIdx m → 𝕂

variable {𝕂 : Type} {m : Fin d → ℕ}

/-- Flatten with S on the rows and its complement on the columns. -/
def flat (S : Finset (Fin d)) (X : Arr 𝕂 m) : Matrix (Coord m S) (Coord m Sᶜ) 𝕂 :=
  Matrix.of fun u v => X fun i =>
    if h : i ∈ S then u ⟨i, h⟩ else v ⟨i, Finset.mem_compl.mpr h⟩

/-- Squared Frobenius norm. The default norm on a function space is unsuitable. -/
def sqF [NormedField 𝕂] (X : Arr 𝕂 m) : ℝ :=
  ∑ a : FullIdx m, ‖X a‖ ^ 2

/-- Rank at most n for every matrix flattening of this single array. -/
def AllCuts [Field 𝕂] (n : ℕ) (Y : Arr 𝕂 m) : Prop :=
  ∀ S : Finset (Fin d), (flat S Y).rank ≤ n

/-- A separate rank-n witness is allowed for each cut. -/
def Cutwise [NormedField 𝕂] (n : ℕ) (X : Arr 𝕂 m) (η : ℝ) : Prop :=
  ∀ S : Finset (Fin d), ∃ Z : Arr 𝕂 m,
    (flat S Z).rank ≤ n ∧ sqF (X - Z) ≤ η

/-- Equation (2) of the main manuscript with N and K fixed before all formats. -/
def FieldClaim (F : Type) [NormedField F] (n N : ℕ) (K : ℝ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (m : Fin d → ℕ), (∀ i, 0 < m i) →
    ∀ (X : Arr F m), sqF X = 1 → ∀ (η : ℝ), 0 ≤ η → Cutwise n X η →
      ∃ Y : Arr F m, AllCuts n Y ∧ (sqF (X - Y)) ^ N ≤ K * (d : ℝ) ^ N * η

end SimApprox
end
end

/-- A common pair of constants for real and complex tensors, for each rank cap. -/
public theorem SimApprox.simultaneous_approximation (n : ℕ) (hn : 1 ≤ n) :
    ∃ (N : ℕ) (K : ℝ), 1 ≤ N ∧ 0 < K ∧
      SimApprox.FieldClaim ℝ n N K ∧ SimApprox.FieldClaim ℂ n N K := by
  sorry

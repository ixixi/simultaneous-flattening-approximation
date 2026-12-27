module

public import SimApprox.Core.Patterns
public import SimApprox.Products.Frobenius

/-! # From exceptional cuts to bounded labels and back -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Products Filter Finset

variable {n d r b : ℕ} {κ H : Type} {E V : Finset (Fin d)}

/-- Keep the original exceptional labels in the output, even when they vary. -/
abbrev CutTuple (κ H : Type) (n r : ℕ) {d : ℕ} (E V : Finset (Fin d)) :=
  CoreTuple κ H (Coord (fun _ => n) E) (Coord (fun _ => n) V) r

def cutPadding (hn : 1 ≤ n) (S : Finset (Fin d)) (h : S.card ≤ b) :
    Padding (Coord (fun _ => n) S) (n^b) := by
  letI : Nonempty (Coord (fun _ => n) S) := ⟨fun _ => ⟨0,hn⟩⟩
  apply paddingOfCard
  change Fintype.card (S → Fin n) ≤ _
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  exact pow_le_pow_right₀ hn h

namespace CoreTuple

variable (hn : 1 ≤ n) (hc : (V ∪ E).card ≤ b)
include hn hc

def cutPattern (hn : 1 ≤ n) (hc : (V ∪ E).card ≤ b)
    (S : Finset (Fin d)) (hs : S ⊆ V ∪ E) : Pattern (n^b) :=
  pattern (cutPadding hn E ((card_le_card subset_union_right).trans hc))
    (cutPadding hn V ((card_le_card subset_union_left).trans hc))
    (cutPadding hn S ((card_le_card hs).trans hc))
    (cutPadding hn ((V ∪ E) \ S) ((card_le_card sdiff_subset).trans hc))
    (coreCoord subset_union_right) (coreCoord subset_union_left)

def cuts (hn : 1 ≤ n) (hc : (V ∪ E).card ≤ b) : Set (Pattern (n^b)) :=
  {q | ∃ S, ∃ hs : S ⊆ V ∪ E, cutPattern hn hc S hs = q}

def padded (hn : 1 ≤ n) (hc : (V ∪ E).card ≤ b) (x : CutTuple κ H n r E V) :=
  x.rows (cutPadding hn E ((card_le_card subset_union_right).trans hc)).get
    (cutPadding hn V ((card_le_card subset_union_left).trans hc)).get

def restored (hn : 1 ≤ n) (hc : (V ∪ E).card ≤ b)
    (y : CoreTuple κ H (Fin (n^b)) (Fin (n^b)) r) : CutTuple κ H n r E V :=
  y.rows (cutPadding hn E ((card_le_card subset_union_right).trans hc)).put
    (cutPadding hn V ((card_le_card subset_union_left).trans hc)).put

theorem pad_cuts [Finite κ] (x : CutTuple κ H n r E V) {δ : ℝ}
    (h : ∀ S ⊆ V ∪ E, ∃ B : Matrix (Coord (fun _ => n) S × Word κ (r^2))
      (Coord (fun _ => n) ((V ∪ E) \ S) × Word κ (r^2)) ℂ, B.rank ≤ r ∧
      ∀ i j, ‖coreMatrix x.T x.C x.L S i j - B i j‖ ≤ δ) :
    ∀ q ∈ cuts hn hc, (padded hn hc x).Approx q.1 q.2 δ := by
  rintro _ ⟨S,hs,rfl⟩
  exact pad_approx x (cutPadding hn E ((card_le_card subset_union_right).trans hc))
    (cutPadding hn V ((card_le_card subset_union_left).trans hc))
    (cutPadding hn S ((card_le_card hs).trans hc))
    (cutPadding hn ((V ∪ E) \ S) ((card_le_card sdiff_subset).trans hc))
    (e := coreCoord subset_union_right) (p := coreCoord subset_union_left) (h S hs)

theorem restore_cuts [Finite κ] (y : CoreTuple κ H (Fin (n^b)) (Fin (n^b)) r)
    (hy : ∀ q ∈ cuts hn hc, (wordKernel y.T y.C y.L q.1 q.2).rank ≤ r) :
    ∀ S ⊆ V ∪ E, (coreMatrix y.T (restored hn hc y).C (restored hn hc y).L S).rank ≤ r := by
  intro S hs
  exact unpad_rank y (cutPadding hn E ((card_le_card subset_union_right).trans hc))
    (cutPadding hn V ((card_le_card subset_union_left).trans hc))
    (cutPadding hn S ((card_le_card hs).trans hc))
    (cutPadding hn ((V ∪ E) \ S) ((card_le_card sdiff_subset).trans hc))
    (coreCoord subset_union_right) (coreCoord subset_union_left)
    (hy (cutPattern hn hc S hs) ⟨S,hs,rfl⟩)

end CoreTuple

theorem entry_le_frob {I J : Type} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (i : I) (j : J) : ‖M i j‖ ≤ frob M := by
  rw [frob,← Real.sqrt_sq (norm_nonneg (M i j))]
  apply Real.sqrt_le_sqrt
  unfold matrixSqF
  exact (single_le_sum (f := fun k => ‖M i k‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
    (single_le_sum (f := fun a => ∑ k, ‖M a k‖^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))

theorem frob_unpad_le {I : Type} [Fintype I] (u : Padding I b) (X : Matrix I (Fin r) ℂ)
    (Y : Matrix (Fin b) (Fin r) ℂ) :
    frob (X - Y.submatrix u.put id) ≤ frob (X.submatrix u.get id - Y) := by
  classical
  let A := X.submatrix u.get id - Y
  have he : X - Y.submatrix u.put id = A.submatrix u.put id := by
    ext i j
    simp only [A,submatrix_apply,Matrix.sub_apply,u.recover _,id_eq]
  rw [he]
  apply Real.sqrt_le_sqrt
  change matrixSqF _ ≤ matrixSqF A
  simp only [matrixSqF,submatrix_apply,id_eq]
  rw [← sum_image (f := fun i => ∑ k, ‖A i k‖ ^ 2) u.recover.injective.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)

end SimApprox
end
end

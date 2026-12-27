module

public import SimApprox.Core.RepairCuts
public import SimApprox.Core.BlockReadout
public import SimApprox.Products.CoreFactor
public import SimApprox.Products.Real
public import SimApprox.Finish.Reconstruct

/-! # Normalized letters and the change of coefficient in the final tuple -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Products
open scoped ComplexConjugate

variable {κ H E V ι α : Type} {r k l m : ℕ}

theorem Products.Sites.coreFactor_real [Fintype α] {F : Sites ι α H r}
    (h : ∀ i a, (F.B i a).map (starRingEnd ℂ) = F.B i a)
    (a₀ : α) (u : Fin k → ι) (v : Fin l → ι) (e : Fin m → ι) (f : (Fin m → α) → ℝ) :
    (F.coreFactor a₀ u v e f).map (starRingEnd ℂ) = F.coreFactor a₀ u v e f := by
  have hz : (F.jointMatrix e f).map (starRingEnd ℂ) = F.jointMatrix e f := by
    rw [Sites.jointMatrix, ← RingHom.mapMatrix_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [RingHom.mapMatrix_apply,Matrix.map_smul' _ _ _ (map_mul _),Sites.block_real h,
      Complex.conj_ofReal]
  rw [Sites.coreFactor,Sites.baseBlock,Sites.baseBlock,Matrix.map_mul,Matrix.map_mul,hz,
    Sites.block_real h,Sites.block_real h]

namespace CoreTuple

/-- The change C ↦ C H, leaving all other polynomial variables intact. -/
def withFactor (x : CoreTuple κ H E V r) (G : Mat r) : CoreTuple κ H E V r :=
  { x with C := x.C * G }

variable [Fintype H] [DecidableEq H] {real : Prop} {π : Equiv.Perm H}
  {x : CoreTuple κ H E V r}

theorem Valid.withFactor (hx : x.Valid real π) (G : Mat r)
    (hg : real → G.map (starRingEnd ℂ) = G) : (x.withFactor G).Valid real π := by
  refine ⟨hx.commute,hx.injective,hx.primary,?_,hx.paired⟩
  intro hr
  obtain ⟨ht,hc,hl⟩ := hx.base hr
  have he : x.C.map (starRingEnd ℂ) = x.C :=
    Matrix.ext fun i j => Complex.conj_eq_iff_im.mpr (hc i j)
  have h : (x.C * G).map (starRingEnd ℂ) = x.C * G := by rw [Matrix.map_mul,he,hg hr]
  exact ⟨ht,fun i j => Complex.conj_eq_iff_im.mp (congrArg (fun M => M i j) h),hl⟩

variable [Fintype κ] [Fintype α] [DecidableEq α]

/-- The local normalized slices as elements of the generated algebra. -/
def Valid.normalizedLetter (hx : x.Valid real π) (c : ι → α → κ → ℂ)
    (a₀ : α) (i : ι) (a : α) : Algebra.adjoin ℂ (Set.range x.T) :=
  ⟨(normalizedSites x.T x.lam x.P c a₀).B i a,
    primaryB_mem hx.primary.1 (primaryEval x.lam (c i) a₀) (primarySlice_mem x.T (c i) a₀) a⟩

theorem Valid.normalizedLetter_eq (hx : x.Valid real π) (c : ι → α → κ → ℂ)
    (a₀ : α) (i : ι) (a : α) :
    (normalizedSites x.T x.lam x.P c a₀).B i a = (hx.normalizedLetter c a₀ i a).val := rfl

theorem Valid.factor_mem (hx : x.Valid real π) (c : ι → α → κ → ℂ)
    (a₀ : α) (u : Fin k → ι) (v : Fin l → ι) (e : Fin m → ι) (f : (Fin m → α) → ℝ) :
    (normalizedSites x.T x.lam x.P c a₀).coreFactor a₀ u v e f ∈
      Algebra.adjoin ℂ (Set.range x.T) :=
  Sites.coreFactor_mem (F := normalizedSites x.T x.lam x.P c a₀)
    ((Algebra.adjoin ℂ (Set.range x.T)).restrictScalars ℝ)
    (fun i a => (hx.normalizedLetter c a₀ i a).property) a₀ u v e f

theorem Valid.normalized_real (hx : x.Valid real π) (hr : real)
    (c : ι → α → κ → ℂ) (hc : ∀ i a g, (c i a g).im = 0) (a₀ : α) :
    (normalizedSites x.T x.lam x.P c a₀).RealData π :=
  Products.normalized_real a₀ (hx.base hr).1 hc (hx.paired hr).1 (hx.paired hr).2

end CoreTuple

theorem UniformModerate.subseq {ρ : ℕ → ℝ} {I : ℕ → Type} {u : (j : ℕ) → I j → ℝ}
    (hu : UniformModerate ρ u) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    UniformModerate (ρ ∘ φ) (ι := fun j => I (φ j)) (fun j => u (φ j)) := by
  obtain ⟨b,hb,h⟩ := hu
  exact ⟨b ∘ φ,hb.subseq hφ,fun j => h (φ j)⟩

end SimApprox
end
end

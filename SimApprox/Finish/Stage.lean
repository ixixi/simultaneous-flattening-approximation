module

public import SimApprox.Finish.Distance
public import SimApprox.Finish.CorrectedSites

/-! # Data retained on passing to a further subsequence -/

@[expose] public section
noncomputable section
namespace SimApprox
open Products Matrix Finset Filter

variable {F H : Type} [RCLike F] {n r l d : ℕ}

/-- A slice stage with the larger exceptional set and the chosen pivot groups. -/
structure PivotStage (X : Arr F (fun _ : Fin d => n)) (a₀ : Fin n) (r l : ℕ) where
  γ : ℝ
  c : ℝ
  R : ℝ
  ε : ℝ
  B : ℝ
  η : ℝ
  Y : SliceStage X r a₀ γ c R ε
  D : Finset (Fin Y.Pᶜ.card)
  pivot : Fin (2*r^2) → Fin l → Y.Label
  coef : Fin (2*r^2) → Y.Label → Fin l → F
  sub : Y.E ⊆ D
  size : D.card ≤ 2 * (r-1) + 2*(r^2)^3
  spans : SpanGroups (generatorColumns Y.generator) Y.site D pivot coef B η

namespace PivotStage
variable {X : Arr F (fun _ : Fin d => n)} {a₀ : Fin n}
    (w : PivotStage X a₀ r l) (f : ScalarView F) (b : Fin (2*r^2))

abbrev P := w.Y.P
abbrev E := w.Y.excluded w.D
abbrev G := (w.P ∪ w.E)ᶜ
abbrev sizeG := Fintype.card ↥w.G
abbrev order := (Fintype.equivFin ↥w.G).symm
abbrev label := w.Y.label w.sub
abbrev coeff := fun u v k => f.map (w.coef u v k)
abbrev A := w.Y.localMatrix f
abbrev raw := fun k => w.A f (w.pivot b k)
abbrev localCoeff := pivotCoeffs (G := w.G) w.label (w.coeff f) b

theorem disjoint : Disjoint w.P w.E := disjoint_axis_map _ _

theorem card : (w.P ∪ w.E).card ≤ r-1 + (2*(r-1) + 2*(r^2)^3) := by
  refine (card_union_le _ _).trans (Nat.add_le_add w.Y.cardP ?_)
  simpa only [E,SliceStage.excluded,card_map] using w.size

theorem full_spans : SpanGroups (generatorColumns (w.A f)) w.Y.support w.Gᶜ w.pivot
    (w.coeff f) w.B w.η := w.Y.spans f w.spans

theorem coeff_bound (i : w.G) (a : Fin n) (k : Fin l) : ‖w.localCoeff f b i a k‖ ≤ w.B :=
  (w.full_spans f).coeff b (w.label i a) k

theorem letter_error (i : w.G) (a : Fin n) (x y : Fin r) :
    ‖w.A f (w.label i a) x y - ∑ k, w.raw f b k x y * w.localCoeff f b i a k‖ ≤ w.η :=
  (w.full_spans f).error b _ (w.Y.label_available w.sub i a) (x,y)

abbrev positions := remainingOrder w.Y.e n w.disjoint w.order
abbrev rows := sliceRows w.positions (w.Y.rowsComplex f)

variable [Fintype H]

abbrev system (T : Fin l → Mat r) (lam : H → Fin l → ℂ) (Q : H → Mat r) :=
  normalizedSites T lam Q (w.localCoeff f b) a₀

def tuple (T : Fin l → Mat r) (lam : H → Fin l → ℂ) (Q : H → Mat r) :
    CutTuple (Fin l) H n r w.E w.P :=
  ⟨T,lam,Q,(w.system f b T lam Q).coefficient w.order (w.rows f),w.Y.frameComplex f⟩

omit [Fintype H] in
theorem frame_norm : frob (w.Y.frameComplex f) = Real.sqrt r := by
  rw [frob,w.Y.frameComplex_norm]

variable [DecidableEq H] {π : Equiv.Perm H} {T : Fin l → Mat r}
    {lam : H → Fin l → ℂ} {Q : H → Mat r}

theorem tuple_valid (hr : 0 < r) (ht : ∀ i k, Commute (T i) (T k))
    (hp : Function.Injective lam ∧ PrimaryDecomposition T lam Q)
    (hreal : f.real → (∀ a i k, (T a i k).im = 0) ∧ PrimaryReality π lam Q) :
    (w.tuple f b T lam Q).Valid f.real π := by
  refine ⟨ht,hp.1,hp.2,?_,fun h => (hreal h).2⟩
  intro h
  obtain ⟨hrT,hl,hq⟩ := hreal h
  refine ⟨hrT,?_,fun _ _ => f.fixed h _⟩
  exact normalized_coefficient_real (c := w.localCoeff f b) a₀ hr (laws_of_primary hp.2)
    hrT (fun _ _ _ => f.fixed h _) hl hq w.order (w.rows f) (fun _ _ _ => f.fixed h _)

end PivotStage
end SimApprox
end
end

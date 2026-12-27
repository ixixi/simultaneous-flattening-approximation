module

public import SimApprox.Finish.Reconstruct
public import SimApprox.Finish.Positions
public import SimApprox.Core.PivotReadout

/-! # Common complex coordinates for a real or complex input

The real case enters complex coordinates only after the slice estimates
have been obtained over the input field. The final array returns through
the same isometric embedding.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Products
open scoped ComplexConjugate

structure ScalarView (F : Type) [RCLike F] where
  map : F →+* ℂ
  real : Prop
  norm : ∀ z, ‖map z‖ = ‖z‖
  fixed : real → ∀ z, (map z).im = 0
  lift : ∀ z : ℂ, (real → z.im = 0) → ∃ w, map w = z

namespace ScalarView

def realView : ScalarView ℝ :=
  ⟨Complex.ofRealHom,True,fun z => Complex.norm_real z,fun _ _ => rfl,
    fun z h => ⟨z.re,Complex.ext rfl (h trivial).symm⟩⟩

def complexView : ScalarView ℂ :=
  ⟨RingHom.id ℂ,False,fun _ => rfl,fun h => h.elim,fun z _ => ⟨z,rfl⟩⟩

variable {d r n : ℕ} {F I J : Type} [RCLike F] (f : ScalarView F) {m : Fin d → ℕ}

theorem conjugate (hr : f.real) (z : F) : conj (f.map z) = f.map z :=
  Complex.conj_eq_iff_im.mpr (f.fixed hr z)

theorem sq [Fintype I] [Fintype J] (M : Matrix I J F) :
    matrixSqF (M.map f.map) = matrixSqF M := by
  simp only [matrixSqF,Matrix.map_apply,f.norm]

theorem sq_sub [Fintype I] [Fintype J] (M N : Matrix I J F) :
    matrixSqF (M.map f.map - N.map f.map) = matrixSqF (M-N) := by
  simpa only [Matrix.map_sub _ (map_sub f.map)] using f.sq (M-N)

theorem error (X Y : Arr F m) :
    sqF (f.map ∘ X - f.map ∘ Y) = sqF (X-Y) := by
  simp only [sqF,Pi.sub_apply,Function.comp_apply,← map_sub,f.norm]

theorem rank (X : Arr F m) (S : Finset (Fin d)) :
    (flat S (f.map ∘ X)).rank = (flat S X).rank :=
  rank_field_map f.map (flat S X)

theorem cutwise {X : Arr F m} {η : ℝ} (hx : Cutwise r X η) : Cutwise r (f.map ∘ X) η := by
  intro S
  obtain ⟨Y,hr,he⟩ := hx S
  exact ⟨f.map ∘ Y,(f.rank Y S).trans_le hr,(f.error X Y).trans_le he⟩

theorem descend (X : Arr F m) (Y : Arr ℂ m) (hy : AllCuts r Y)
    (hr : f.real → ∀ a, (Y a).im = 0) :
    ∃ V, AllCuts r V ∧ sqF (X - V) = sqF (f.map ∘ X - Y) := by
  choose V hV using fun a => f.lift (Y a) (fun h => hr h a)
  have h : f.map ∘ V = Y := funext hV
  subst Y
  exact ⟨V,fun S => (f.rank V S).symm.trans_le (hy S),(f.error X V).symm⟩

theorem spanGroups {ι α β : Type} [DecidableEq ι] {k t : ℕ} {A : Matrix α β F}
    {site : β → Finset ι} {D : Finset ι} {p : Fin t → Fin k → β}
    {c : Fin t → β → Fin k → F} {B η : ℝ} (h : SpanGroups A site D p c B η) :
    SpanGroups (A.map f.map) site D p (fun b v i => f.map (c b v i)) B η := by
  refine ⟨h.available,h.separate,fun b v i => (f.norm _).trans_le (h.coeff b v i),?_⟩
  intro b v hv x
  simpa only [map_sub,map_sum,map_mul,Matrix.map_apply] using
    (f.norm _).trans_le (h.error b v hv x)

theorem comm_error (A B : Matrix (Fin r) (Fin r) F) (i k : Fin r) :
    ‖(A.map f.map * B.map f.map - B.map f.map * A.map f.map) i k‖ =
      ‖(A * B - B * A) i k‖ := by
  rw [← Matrix.map_mul,← Matrix.map_mul,← Matrix.map_sub,Matrix.map_apply,f.norm]
  exact map_sub f.map

end ScalarView
end SimApprox
end
end

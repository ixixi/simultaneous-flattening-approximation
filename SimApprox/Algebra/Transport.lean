module

public import SimApprox.Algebra.Separate
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! # Primary components in the original basis

The generated algebra, the projection identities and the ordered mixed
products are preserved by a complex algebra automorphism. Apply this to
unitary conjugation to leave the triangularizing basis.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {r : ℕ} {H κ : Type} [Fintype H] [DecidableEq H]

/-- Basis-independent conclusions of the primary decomposition. -/
def PrimaryDecomposition (T : κ → Matrix (Fin r) (Fin r) ℂ) (lam : H → κ → ℂ)
    (P : H → Matrix (Fin r) (Fin r) ℂ) : Prop :=
  (∀ h, P h ∈ Algebra.adjoin ℂ (Set.range T)) ∧
  (∀ h, P h ≠ 0) ∧ (∀ h, IsIdempotentElem (P h)) ∧
  (∀ h j, P h * P j = if h = j then P h else 0) ∧
  (∑ h, P h) = 1 ∧ (∀ h a, Commute (P h) (T a)) ∧
  ∀ h (l : Fin r → κ), (List.ofFn fun i => T (l i) - lam h (l i) • 1).prod * P h = 0

/-- Forget the upper triangular coordinates and the diagonal labels. -/
theorem IsPrimarySystem.decomposition {g : Fin r → H}
    {T : κ → Matrix (Fin r) (Fin r) ℂ} {lam : H → κ → ℂ}
    {P : H → Matrix (Fin r) (Fin r) ℂ} (hp : IsPrimarySystem g T lam P) :
    PrimaryDecomposition T lam P := by
  obtain ⟨hm,_,_,h⟩ := hp
  exact ⟨hm,h⟩

/-- Transport all identities, including membership in the algebra of the
transformed generators, along an algebra automorphism. -/
theorem PrimaryDecomposition.map {T : κ → Matrix (Fin r) (Fin r) ℂ} {lam : H → κ → ℂ}
    {P : H → Matrix (Fin r) (Fin r) ℂ} (hp : PrimaryDecomposition T lam P)
    (e : Matrix (Fin r) (Fin r) ℂ ≃ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ) :
    PrimaryDecomposition (fun a => e (T a)) lam (fun h => e (P h)) := by
  obtain ⟨hm,hn,hi,hmul,hs,hc,hprod⟩ := hp
  have hsub : Algebra.adjoin ℂ (Set.range T) ≤
      (Algebra.adjoin ℂ (Set.range fun a => e (T a))).comap e.toAlgHom := by
    apply Algebra.adjoin_le
    rintro _ ⟨a,rfl⟩
    exact Algebra.subset_adjoin ⟨a,rfl⟩
  refine ⟨fun h => hsub (hm h), ?_, fun h => (hi h).map e, ?_, ?_,
    fun h a => (hc h a).map e, ?_⟩
  · exact fun h he => hn h (e.injective (he.trans (map_zero e).symm))
  · intro h j
    rw [← map_mul,hmul]
    split
    · rfl
    exact map_zero e
  · rw [← map_sum,hs,map_one]
  · intro h l
    have he := congrArg e (hprod h l)
    simpa only [map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_sub,
      map_smul, map_one, map_zero] using he

/-- Given the primary system for Qᴴ T Q, conjugate its projections back
to get the primary decomposition for T in the original coordinates. -/
theorem transport_primary (T : κ → Matrix (Fin r) (Fin r) ℂ) (lam : H → κ → ℂ)
    (Q : Matrix (Fin r) (Fin r) ℂ) (hQ : Q ∈ Matrix.unitaryGroup (Fin r) ℂ)
    {g : Fin r → H} (P' : H → Matrix (Fin r) (Fin r) ℂ)
    (h : IsPrimarySystem g (fun a => Qᴴ * T a * Q) lam P') :
    PrimaryDecomposition T lam (fun h => Q * P' h * Qᴴ) := by
  let e := (Unitary.conjStarAlgAut ℂ (Matrix (Fin r) (Fin r) ℂ) ⟨Q,hQ⟩).toAlgEquiv
  change IsPrimarySystem g (fun a => e.symm (T a)) lam P' at h
  have hm := h.decomposition.map e
  simp only [AlgEquiv.apply_symm_apply] at hm
  exact hm

end SimApprox
end
end

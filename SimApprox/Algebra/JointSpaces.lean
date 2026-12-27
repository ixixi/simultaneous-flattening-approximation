module

public import SimApprox.Algebra.Transport
public import SimApprox.Algebra.Conjugate
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Joint generalized eigenspaces in the original basis

The difference with a distinct joint character is invertible on a
primary component for at least one generator. Bézout's identity gives
a two-sided inverse on the component for every power of that difference.
Thus the image of each primary projection is the intersection of the
corresponding generalized eigenspaces, without a basis change.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Polynomial

variable {κ H : Type} {r : ℕ}
    {T : κ → Matrix (Fin r) (Fin r) ℂ}
    {lam : H → κ → ℂ} {P : H → Matrix (Fin r) (Fin r) ℂ}

private theorem shift_inverse {A Q : Matrix (Fin r) (Fin r) ℂ} {a b : ℂ}
    (hab : a ≠ b) (hc : Commute Q A) (he : IsIdempotentElem Q)
    (hq : (A - a • 1)^r * Q = 0) (k : ℕ) :
    ∃ R, Q * R = R ∧ R * (A - b • 1)^k * Q = Q ∧ (A - b • 1)^k * R * Q = Q := by
  have h := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
  obtain ⟨u,v,hid⟩ := h.pow (m := r) (n := k)
  have h₁ := congrArg (fun p => aeval A p * Q) hid
  rw [mul_comm v] at hid
  have h₂ := congrArg (fun p => aeval A p * Q) hid
  simp only [map_add,map_mul,map_pow,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
    map_one,Matrix.add_mul,Matrix.mul_assoc,hq,mul_zero,zero_add,Matrix.one_mul] at h₁ h₂
  have hm := (hc.sub_right ((Commute.one_right _).smul_right b)).pow_right k
  refine ⟨Q * aeval A v,by rw [← Matrix.mul_assoc,he.eq],?_,?_⟩
  · rw [Matrix.mul_assoc,Matrix.mul_assoc,h₁,he.eq]
  rw [← Matrix.mul_assoc _ Q,← hm.eq,Matrix.mul_assoc,Matrix.mul_assoc,h₂,he.eq]

variable [Fintype H] [DecidableEq H]

/-- The inverse may depend on the power k. The generator is chosen once
for the two distinct character labels. -/
theorem PrimaryDecomposition.other_inverse (h : PrimaryDecomposition T lam P)
    (hinj : Function.Injective lam) {g b : H} (hgb : g ≠ b) :
    ∃ i, ∀ k : ℕ, ∃ R, P g * R = R ∧
      R * (T i - lam b i • 1)^k * P g = P g ∧ (T i - lam b i • 1)^k * R * P g = P g := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hinj.ne hgb)
  exact ⟨i,shift_inverse hi (h.2.2.2.2.2.1 g i) (h.2.2.1 g)
    (primary_power_zero T lam P h.2.2.2.2.2.2 g i)⟩

theorem PrimaryDecomposition.mem_range_iff (h : PrimaryDecomposition T lam P)
    (g : H) (v : Fin r → ℂ) :
    v ∈ LinearMap.range (P g).mulVecLin ↔ (P g).mulVec v = v := by
  constructor
  · rintro ⟨u,rfl⟩
    rw [mulVecLin_apply,mulVec_mulVec,(h.2.2.1 g).eq]
  exact fun hv => ⟨v,hv⟩


/-- On a different primary image at least one shifted generator is bijective. -/
theorem PrimaryDecomposition.other_bijective (h : PrimaryDecomposition T lam P)
    (hinj : Function.Injective lam) {g b : H} (hgb : g ≠ b) :
    ∃ i, Set.BijOn (T i - lam b i • 1).mulVec
      (LinearMap.range (P g).mulVecLin) (LinearMap.range (P g).mulVecLin) := by
  obtain ⟨i,hR⟩ := h.other_inverse hinj hgb
  obtain ⟨R,hr,hleft,hright⟩ := hR 1
  rw [pow_one] at hleft hright
  let D := T i - lam b i • 1
  have hc : Commute (P g) D := (h.2.2.2.2.2.1 g i).sub_right
    ((Commute.one_right _).smul_right (lam b i))
  have left (v) (hv : v ∈ LinearMap.range (P g).mulVecLin) :
      R.mulVec (D.mulVec v) = v := by
    have he := (h.mem_range_iff g v).mp hv
    rw [← he,mulVec_mulVec,mulVec_mulVec,hleft]
  refine ⟨i,?_,?_,?_⟩
  · intro v hv
    apply (h.mem_range_iff g _).mpr
    change (P g).mulVec (D.mulVec v) = D.mulVec v
    rw [mulVec_mulVec,hc.eq,← mulVec_mulVec,(h.mem_range_iff g v).mp hv]
  · intro v hv w hw he
    exact (left v hv).symm.trans ((congrArg R.mulVec he).trans (left w hw))
  intro v hv
  refine ⟨R.mulVec v,(h.mem_range_iff g _).mpr ?_,?_⟩
  · rw [mulVec_mulVec,hr]
  have he := (h.mem_range_iff g v).mp hv
  rw [← he,mulVec_mulVec,mulVec_mulVec,hright]

private theorem shift_pow_apply (A : Matrix (Fin r) (Fin r) ℂ) (z : ℂ) (k : ℕ)
    (v : Fin r → ℂ) :
    ((A.mulVecLin - z • 1)^k) v = ((A - z • 1)^k).mulVec v := by
  have h : A.mulVecLin - z • 1 = (A - z • 1).mulVecLin := by
    apply LinearMap.ext
    intro x
    simp only [mulVecLin_apply,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self]
  rw [h,← mulVecLin_pow,mulVecLin_apply]

/-- The primary images are precisely the simultaneous generalized
eigenspaces. No uniform bound on the orders is needed in the definition
of the eigenspaces on the right. -/
theorem PrimaryDecomposition.range_eq_joint (h : PrimaryDecomposition T lam P)
    (hinj : Function.Injective lam) (g : H) :
    LinearMap.range (P g).mulVecLin =
      ⨅ i, Module.End.maxGenEigenspace (T i).mulVecLin (lam g i) := by
  ext v
  rw [Submodule.mem_iInf]
  constructor
  · rintro ⟨w,rfl⟩ i
    refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨r,?_⟩
    rw [shift_pow_apply,mulVecLin_apply,mulVec_mulVec,
      primary_power_zero T lam P h.2.2.2.2.2.2 g i,zero_mulVec]
  intro hv
  have kill (b : H) (hbg : b ≠ g) : (P b).mulVec v = 0 := by
    obtain ⟨i,hR⟩ := h.other_inverse hinj hbg
    obtain ⟨k,hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp (hv i)
    rw [shift_pow_apply] at hk
    obtain ⟨R,_,hleft,_⟩ := hR k
    have hc := ((h.2.2.2.2.2.1 b i).sub_right
      ((Commute.one_right _).smul_right (lam g i))).pow_right k
    rw [← hleft,Matrix.mul_assoc,← hc.eq,← mulVec_mulVec,← mulVec_mulVec,hk,
      mulVec_zero,mulVec_zero]
  apply (h.mem_range_iff g _).mpr
  calc
    _ = ∑ b, (P b).mulVec v :=
      (Finset.sum_eq_single_of_mem g (Finset.mem_univ _) (fun b _ => kill b)).symm
    _ = _ := by rw [← Matrix.sum_mulVec,h.2.2.2.2.1,Matrix.one_mulVec]

end SimApprox
end
end

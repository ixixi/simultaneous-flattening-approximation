module

public import SimApprox.Algebra.Primary
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Conjugation of primary components

Conjugate the annihilation equations in the original real coordinates.
Bézout's identity for powers at distinct eigenvalues forces all unmatched
products to vanish. The two resolutions of the identity then identify
each conjugated projection without reference to a triangularizing basis.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Polynomial
open scoped ComplexConjugate

variable {r : ℕ} {H κ : Type}

/-- A component at one eigenvalue annihilates any generalized eigenvector
at another eigenvalue. The matrix on the right need not commute with A. -/
theorem distinct_primary_mul_zero {A P R : Matrix (Fin r) (Fin r) ℂ}
    {a b : ℂ} (hab : a ≠ b) (hc : Commute P A)
    (hp : (A - a • 1) ^ r * P = 0) (hr : (A - b • 1) ^ r * R = 0) :
    P * R = 0 := by
  have he := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
  obtain ⟨u,v,huv⟩ := he.pow (m := r) (n := r)
  rw [mul_comm u] at huv
  have hid := congrArg (aeval A) huv
  simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_one,
    Algebra.algebraMap_eq_smul_one] at hid
  have hp' : P * (A - a • 1) ^ r = 0 :=
    ((hc.sub_right ((Commute.one_right _).smul_right a)).pow_right r).eq.trans hp
  calc
    P * R = P * ((A - a • 1) ^ r * aeval A u + aeval A v * (A - b • 1) ^ r) * R := by
      rw [hid, Matrix.mul_one]
    _ = 0 := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, hp', zero_mul, zero_add,
        Matrix.mul_assoc, Matrix.mul_assoc, hr, mul_zero, mul_zero]

/-- Repeating one label in the mixed vanishing identity gives the
individual generalized eigenvalue equations. -/
theorem primary_power_zero (T : κ → Matrix (Fin r) (Fin r) ℂ)
    (lam : H → κ → ℂ) (P : H → Matrix (Fin r) (Fin r) ℂ)
    (hm : ∀ h (l : Fin r → κ),
      (List.ofFn fun i => T (l i) - lam h (l i) • 1).prod * P h = 0) :
    ∀ h a, (T a - lam h a • 1) ^ r * P h = 0 := by
  intro h a
  have he := hm h (fun _ => a)
  rw [List.prod_eq_pow_length _ (T a - lam h a • 1) (by
    intro B hB
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hB
    rfl), List.length_ofFn] at he
  exact he

/-- For real generators, conjugation induces an involutive permutation of
the components and their joint characters. No triangular basis is assumed. -/
theorem primary_conjugation [Fintype H]
    (T : κ → Matrix (Fin r) (Fin r) ℂ) (lam : H → κ → ℂ)
    (P : H → Matrix (Fin r) (Fin r) ℂ) (hreal : ∀ a i j, (T a i j).im = 0)
    (hlam : Function.Injective lam) (hne : ∀ h, P h ≠ 0)
    (hs : ∑ h, P h = 1) (hc : ∀ h a, Commute (P h) (T a))
    (hp : ∀ h a, (T a - lam h a • 1) ^ r * P h = 0) :
    ∃ σ : Equiv.Perm H, Function.Involutive σ ∧
      (∀ h a, conj (lam h a) = lam (σ h) a) ∧
      ∀ h, (P h).map (starRingEnd ℂ) = P (σ h) := by
  classical
  let C : Matrix (Fin r) (Fin r) ℂ →+* Matrix (Fin r) (Fin r) ℂ := (starRingEnd ℂ).mapMatrix
  let R (h : H) := C (P h)
  let mu (h : H) (a : κ) := conj (lam h a)
  have hC (A) : C (C A) = A := by
    ext i j
    exact Complex.conj_conj (A i j)
  have ht (a) : C (T a) = T a := by
    ext i j
    exact Complex.conj_eq_iff_im.mpr (hreal a i j)
  have hsc (z : ℂ) : C (z • 1) = conj z • 1 := by
    unfold C
    rw [RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _),
      ← RingHom.mapMatrix_apply, map_one]
  have hr (h a) : (T a - mu h a • 1) ^ r * R h = 0 := by
    have he := congrArg C (hp h a)
    rw [map_mul,map_pow,map_sub,ht,hsc,map_zero] at he
    exact he
  have hcross (j h) (hj : lam j ≠ mu h) : P j * R h = 0 := by
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hj
    exact distinct_primary_mul_zero ha (hc j a) (hp j a) (hr h a)
  have hsr : ∑ h, R h = 1 := by
    unfold R
    rw [← map_sum,hs,map_one]
  have hex (h) : ∃ j, lam j = mu h := by
    by_contra! hb
    have hz : R h = 0 := by
      rw [← Matrix.one_mul (R h), ← hs, Finset.sum_mul]
      exact Finset.sum_eq_zero (fun j _ => hcross j h (hb j))
    apply hne h
    rw [← hC (P h)]
    exact (congrArg C hz).trans (map_zero C)
  choose σ hσ using hex
  have hi : Function.Involutive σ := by
    intro h
    apply hlam
    rw [hσ]
    funext a
    unfold mu
    rw [hσ]
    exact Complex.conj_conj _
  refine ⟨Function.Involutive.toPerm σ hi, hi, fun h a => (congrFun (hσ h) a).symm, ?_⟩
  intro h
  change R h = P (σ h)
  calc
    R h = (∑ j, P j) * R h := by rw [hs, Matrix.one_mul]
    _ = P (σ h) * R h := by
      rw [Finset.sum_mul]
      apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
      intro j _ hj
      exact hcross j h (fun he => hj (hlam (he.trans (hσ h).symm)))
    _ = P (σ h) * (∑ j, R j) := by
      rw [Finset.mul_sum]
      symm
      apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
      intro j _ hj
      exact hcross (σ h) j (fun he => hj (hi.injective (hlam ((hσ j).trans he.symm))))
    _ = P (σ h) := by rw [hsr, Matrix.mul_one]

open Filter in
/-- For a sequence of decompositions with the same finite index set, a single
involution implements conjugation throughout a subsequence. -/
theorem fixed_primary_conjugation [Fintype H]
    (lam : ℕ → H → κ → ℂ) (P : ℕ → H → Matrix (Fin r) (Fin r) ℂ)
    (hh : ∀ j, ∃ σ : Equiv.Perm H, Function.Involutive σ ∧
      (∀ h a, conj (lam j h a) = lam j (σ h) a) ∧
      ∀ h, (P j h).map (starRingEnd ℂ) = P j (σ h)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (σ : Equiv.Perm H), Function.Involutive σ ∧
      (∀ j h a, conj (lam (φ j) h a) = lam (φ j) (σ h) a) ∧
      ∀ j h, (P (φ j) h).map (starRingEnd ℂ) = P (φ j) (σ h) := by
  classical
  let valid (σ : Equiv.Perm H) (j : ℕ) := Function.Involutive σ ∧
    (∀ h a, conj (lam j h a) = lam j (σ h) a) ∧
    ∀ h, (P j h).map (starRingEnd ℂ) = P j (σ h)
  have hf : ∃ᶠ j in atTop, ∃ σ, valid σ j := (Eventually.of_forall hh).frequently
  obtain ⟨σ,hσ⟩ := frequently_exists.mp hf
  obtain ⟨φ,hφ,hv⟩ := extraction_forall_of_frequently (P := fun _ => valid σ) (fun _ => hσ)
  exact ⟨φ,hφ,σ,(hv 0).1,fun j => (hv j).2.1,fun j => (hv j).2.2⟩

end SimApprox
end
end

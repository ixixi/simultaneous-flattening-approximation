module

public import SimApprox.Core.Persistence
public import SimApprox.Core.Kernel
public import SimApprox.Products.Recompute

/-! # The fixed primary equations in the final repair

There is one equation for every matrix entry. In the real case the
last two families fix the conjugation permutation of the components.
No variable depends on the number of regular sites.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Products Matrix
open scoped ComplexConjugate

variable {r : ℕ} {κ H σ : Type} [Fintype H] [DecidableEq H]

abbrev PrimaryEqIndex (H κ : Type) (r : ℕ) (real : Prop) :=
  ((H × H ⊕ Unit ⊕ H × κ ⊕ H × (Fin r → κ)) × Fin r × Fin r) ⊕
    (PLift real × (H × κ ⊕ H × Fin r × Fin r))

def PrimaryReality (π : Equiv.Perm H) (lam : H → κ → ℂ) (P : H → Mat r) : Prop :=
  (∀ h a, conj (lam h a) = lam (π h) a) ∧ ∀ h, (P h).map (starRingEnd ℂ) = P (π h)

def primaryResidual (real : Prop) (π : Equiv.Perm H) (T : κ → Mat r)
    (lam : H → κ → ℂ) (P : H → Mat r) : PrimaryEqIndex H κ r real → ℂ
  | .inl (.inl (h,g),i,k) => (P h * P g - (if h = g then P h else 0)) i k
  | .inl (.inr (.inl _),i,k) => ((∑ h, P h) - 1) i k
  | .inl (.inr (.inr (.inl (h,a))),i,k) => (P h * T a - T a * P h) i k
  | .inl (.inr (.inr (.inr (h,l))),i,k) =>
      ((List.ofFn fun i => T (l i) - lam h (l i) • 1).prod * P h) i k
  | .inr (_, .inl (h,a)) => conj (lam h a) - lam (π h) a
  | .inr (_, .inr (h,i,k)) => conj (P h i k) - P (π h) i k

theorem primaryResidual_zero_iff (real : Prop) (π : Equiv.Perm H) (T : κ → Mat r)
    (lam : H → κ → ℂ) (P : H → Mat r) :
    (∀ t, primaryResidual real π T lam P t = 0) ↔
      Laws T lam P ∧ (real → PrimaryReality π lam P) := by
  constructor
  · intro h
    refine ⟨⟨fun b g => sub_eq_zero.mp (Matrix.ext fun i k => h (.inl (.inl (b,g),i,k))),
      sub_eq_zero.mp (Matrix.ext fun i k => h (.inl (.inr (.inl ()),i,k))),
      fun b a => sub_eq_zero.mp (Matrix.ext fun i k => h (.inl (.inr (.inr (.inl (b,a))),i,k))),
      fun b l => Matrix.ext fun i k => h (.inl (.inr (.inr (.inr (b,l))),i,k))⟩,?_⟩
    intro hr
    exact ⟨fun b a => sub_eq_zero.mp (h (.inr (⟨hr⟩,.inl (b,a)))),
      fun b => Matrix.ext fun i k => sub_eq_zero.mp (h (.inr (⟨hr⟩,.inr (b,i,k))))⟩
  rintro ⟨hs,hc⟩ (⟨(⟨b,g⟩|_|⟨b,a⟩|⟨b,l⟩),i,k⟩|⟨⟨hr⟩,(⟨b,a⟩|⟨b,i,k⟩)⟩)
  · simp only [primaryResidual,hs.mul,sub_self,Matrix.zero_apply]
  · simp only [primaryResidual,hs.sum,sub_self,Matrix.zero_apply]
  · simp only [primaryResidual,(hs.comm b a).eq,sub_self,Matrix.zero_apply]
  · simp only [primaryResidual,hs.mixed,Matrix.zero_apply]
  · exact sub_eq_zero.mpr ((hc hr).1 b a)
  · exact sub_eq_zero.mpr (congrArg (fun A : Mat r => A i k) ((hc hr).2 b))

theorem polynomial_primaryResidual (real : Prop) (π : Equiv.Perm H)
    {T : (σ → ℂ) → κ → Mat r} {lam : (σ → ℂ) → H → κ → ℂ} {P : (σ → ℂ) → H → Mat r}
    (ht : ∀ a, IsPolynomialMatrix (fun x => T x a))
    (hl : ∀ h a, IsComplexPolynomial (fun x => lam x h a))
    (hp : ∀ h, IsPolynomialMatrix (fun x => P x h)) (t : PrimaryEqIndex H κ r real) :
    IsComplexPolynomial (fun x => primaryResidual real π (T x) (lam x) (P x) t) := by
  rcases t with (⟨(⟨b,g⟩|_|⟨b,a⟩|⟨b,l⟩),i,k⟩|⟨_,(⟨b,a⟩|⟨b,i,k⟩)⟩)
  · have hu : IsPolynomialMatrix (fun x => if b = g then P x b else 0) := by
      by_cases he : b = g
      · simpa only [ite_eq_left he] using hp b
      · simp only [ite_eq_right he]
        exact IsPolynomialMatrix.const _
    exact (((hp b).mul (hp g)).sub hu) i k
  · have hu : IsPolynomialMatrix (fun x => ∑ h, P x h) := by
      intro u v
      simp only [Matrix.sum_apply]
      exact IsComplexPolynomial.sum (f := fun h x => P x h u v) _ fun h _ => hp h u v
    exact (hu.sub (IsPolynomialMatrix.const 1)) i k
  · exact (((hp b).mul (ht a)).sub ((ht a).mul (hp b))) i k
  · have hu : IsPolynomialMatrix (fun x =>
        (List.ofFn fun i => T x (l i) - lam x b (l i) • 1).prod) := by
      have hw := IsPolynomialMatrix.list_prod
        (A := fun a x => T x a - lam x b a • 1)
        (fun a => (ht a).sub ((IsPolynomialMatrix.const _).smul (hl b a))) (List.ofFn l)
      simpa only [List.map_ofFn,Function.comp_def] using hw
    exact (hu.mul (hp b)) i k
  · exact (hl b a).conj.sub (hl _ _)
  · exact (hp b i k).conj.sub (hp _ _ _)

end SimApprox
end
end

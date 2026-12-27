module

public import SimApprox.Core.Equations

/-! # Coordinates of the bounded variables in the final repair -/

@[expose] public section
noncomputable section
namespace SimApprox
open Products Filter

/-- The exceptional row labels E and reference labels V are fixed finite types. -/
structure CoreTuple (κ H E V : Type) (r : ℕ) where
  T : κ → Mat r
  lam : H → κ → ℂ
  P : H → Mat r
  C : Matrix E (Fin r) ℂ
  L : Matrix V (Fin r) ℂ

namespace CoreTuple
variable {κ H E V : Type} {r : ℕ}

abbrev Index (κ H E V : Type) (r : ℕ) :=
  (κ × Fin r × Fin r) ⊕ (H × κ) ⊕ (H × Fin r × Fin r) ⊕ (E × Fin r) ⊕ (V × Fin r)

def pack (x : CoreTuple κ H E V r) : Index κ H E V r → ℂ
  | .inl (a,i,k) => x.T a i k
  | .inr (.inl (h,a)) => x.lam h a
  | .inr (.inr (.inl (h,i,k))) => x.P h i k
  | .inr (.inr (.inr (.inl (e,i)))) => x.C e i
  | .inr (.inr (.inr (.inr (p,i)))) => x.L p i

def unpack (x : Index κ H E V r → ℂ) : CoreTuple κ H E V r where
  T a := Matrix.of fun i k => x (.inl (a,i,k))
  lam h a := x (.inr (.inl (h,a)))
  P h := Matrix.of fun i k => x (.inr (.inr (.inl (h,i,k))))
  C := Matrix.of fun e i => x (.inr (.inr (.inr (.inl (e,i)))))
  L := Matrix.of fun p i => x (.inr (.inr (.inr (.inr (p,i)))))

theorem unpack_pack (x : CoreTuple κ H E V r) : unpack x.pack = x := rfl

theorem pack_unpack (x : Index κ H E V r → ℂ) : (unpack x).pack = x := by
  funext s
  rcases s with (⟨a,i,k⟩|⟨h,a⟩|⟨h,i,k⟩|⟨e,i⟩|⟨p,i⟩) <;> rfl

def realVars (real : Prop) : Set (Index κ H E V r) :=
  {s | real ∧ (match s with
    | .inl _ => True
    | .inr (.inl _) => False
    | .inr (.inr (.inl _)) => False
    | .inr (.inr (.inr _)) => True)}

def IsReal (x : CoreTuple κ H E V r) : Prop :=
  (∀ a i k, (x.T a i k).im = 0) ∧ (∀ e i, (x.C e i).im = 0) ∧ ∀ p i, (x.L p i).im = 0

theorem isReal_iff (x : CoreTuple κ H E V r) (real : Prop) :
    (real → x.IsReal) ↔ ∀ s ∈ realVars real, (x.pack s).im = 0 := by
  constructor
  · rintro h (⟨a,i,k⟩|⟨b,a⟩|⟨b,i,k⟩|⟨e,i⟩|⟨p,i⟩) ⟨hr,hf⟩
    · exact (h hr).1 a i k
    · exact False.elim hf
    · exact False.elim hf
    · exact (h hr).2.1 e i
    · exact (h hr).2.2 p i
  intro h hr
  exact ⟨fun a i k => h (.inl (a,i,k)) ⟨hr,trivial⟩,
    fun e i => h (.inr (.inr (.inr (.inl (e,i))))) ⟨hr,trivial⟩,
    fun p i => h (.inr (.inr (.inr (.inr (p,i))))) ⟨hr,trivial⟩⟩

variable [Fintype H] [DecidableEq H]

structure Valid (x : CoreTuple κ H E V r) (real : Prop) (π : Equiv.Perm H) : Prop where
  commute : ∀ a b, Commute (x.T a) (x.T b)
  injective : Function.Injective x.lam
  primary : PrimaryDecomposition x.T x.lam x.P
  base : real → x.IsReal
  paired : real → PrimaryReality π x.lam x.P

omit [Fintype H] [DecidableEq H] in
theorem moderate_pack {ρ : ℕ → ℝ} {x : ℕ → CoreTuple κ H E V r}
    (ht : ∀ a i k, Moderate ρ (fun j => ‖(x j).T a i k‖))
    (hl : ∀ h a, Moderate ρ (fun j => ‖(x j).lam h a‖))
    (hp : ∀ h i k, Moderate ρ (fun j => ‖(x j).P h i k‖))
    (hc : ∀ e i, Moderate ρ (fun j => ‖(x j).C e i‖))
    (hv : ∀ p i, Moderate ρ (fun j => ‖(x j).L p i‖)) :
    ∀ s, Moderate ρ (fun j => ‖(x j).pack s‖) := by
  rintro (⟨a,i,k⟩|⟨h,a⟩|⟨h,i,k⟩|⟨e,i⟩|⟨p,i⟩)
  · exact ht a i k
  · exact hl h a
  · exact hp h i k
  · exact hc e i
  · exact hv p i

end CoreTuple
end SimApprox
end
end

module

public import SimApprox.Products.Dual
public import SimApprox.Products.Frobenius

/-! # Bounds on all products of the component inverses and the dual site arrays -/

@[expose] public section
noncomputable section
namespace SimApprox.Products
open scoped ComplexConjugate

variable {r d m : ℕ} {H ι α β : Type} [Fintype H] [Fintype α] {C : ℝ}

namespace Sites

variable {F : Sites ι α H r}

theorem Valid.K_bound (hf : F.Valid) (hb : F.Bounded C) (h : H) (i : ι) : frob (F.K h i) ≤ C := by
  have he : vecNorm (fun a => conj (F.w h i a)) = 1 := by
    simpa only [vecNorm,RCLike.norm_conj] using hf.unit h i
  apply (frob_scalar_contraction _ _).trans
  rw [he,one_mul]
  exact hb.centered h i

theorem Valid.invJ_bound (hf : F.Valid) (hb : F.Bounded C) (h : H) (i : ι) :
    frob (F.invJ h i) ≤ (r : ℝ) * C ^ r := by
  have hk := hf.K_bound hb h i
  have hc := zero_le_one.trans hb.one
  have ht (b : ℕ) : frob ((-F.K h i)^b * F.P h) ≤ C ^ (b+1) := by
    induction b with
    | zero => rw [pow_zero,one_mul,Nat.zero_add,pow_one]; exact hb.proj h
    | succ b ih =>
      rw [pow_succ' _ b, Matrix.mul_assoc, pow_succ' C]
      exact (frob_mul _ _).trans (mul_le_mul ((frob_neg _).trans_le hk) ih (frob_nonneg _) hc)
  rw [invJ,Finset.sum_mul]
  apply (frob_sum _ _).trans
  have he := Finset.sum_le_card_nsmul (Finset.range r)
    (fun b => frob ((-F.K h i)^b * F.P h)) (C ^ r)
    (fun b hbr => (ht b).trans (pow_le_pow_right₀ hb.one (Finset.mem_range.mp hbr)))
  simpa only [Finset.card_range,nsmul_eq_mul] using he

def inverseBound (r : ℕ) (C : ℝ) := C + C * ((r : ℝ) * C ^ r)

theorem Valid.inverseSites_bounded [Fintype β] (hf : F.Valid) (hb : F.Bounded C)
    (z : H → ι → β → ℂ) (hz : ∀ h i, vecNorm (z h i) = 1) :
    (F.inverseSites z).Bounded (inverseBound r C) := by
  have hc := zero_le_one.trans hb.one
  have hu : C ≤ inverseBound r C := le_add_of_nonneg_right (by positivity)
  refine ⟨hb.one.trans hu,fun h => (hb.proj h).trans hu,?_⟩
  intro h i
  change arrayNorm (fun a => z h i a • F.correction h i) ≤ _
  rw [arrayNorm_smul,hz,one_mul,hf.correction_eq,frob_neg]
  exact (frob_mul _ _).trans ((mul_le_mul (hf.K_bound hb h i) (hf.invJ_bound hb h i)
    (frob_nonneg _) hc).trans (le_add_of_nonneg_left hc))

theorem Valid.dual_bounded (hf : F.Valid) (hb : F.Bounded C) :
    F.dual.Bounded (inverseBound r C) := by
  refine hf.inverseSites_bounded hb _ (fun h i => ?_)
  simpa only [vecNorm,RCLike.norm_conj] using hf.unit h i

theorem moderate_inverseBound {ρ c : ℕ → ℝ} (hρ : IsScale ρ) (hc : Moderate ρ c) (r : ℕ) :
    Moderate ρ (fun j => inverseBound r (c j)) :=
  hc.add (hc.mul ((moderate_const hρ r).mul (hc.pow hρ r) hρ) hρ) hρ

variable [DecidableEq H]

/-- Subproducts of the inverses in one component, with P as the identity. -/
theorem Commuting.inverse_product_bound (hf : F.Commuting) (hr : 0 < r)
    (hb : F.Bounded C) (h : H) (e : Fin d → ι) :
    frob ((List.ofFn fun i => F.invJ h (e i)).prod * F.P h) ≤
      componentBound d r (inverseBound r C) := by
  let z := fun (_ : H) (_ : ι) (_ : Unit) => (1 : ℂ)
  have hz (g : H) (i : ι) : vecNorm (z g i) = 1 := by simp [vecNorm,z]
  have hu := hf.toValid.inverseSites_bounded hb z hz
  let B := fun (i : Fin d) (_ : Unit) => F.invJ h (e i)
  have hcomp : Component B (F.P h) (fun _ _ => 1)
      (fun i (_ : Unit) => F.correction h (e i)) := by
    refine ⟨hf.idem h, fun i _ => hf.p_invJ h h (e i), ?_, ?_⟩
    · intro i _
      simp [B, hf.toValid.invJ_right, correction]
    · intro L hL hlen
      have he : ∃ l : List ι, L = l.map (F.correction h) := by
        clear hlen
        induction L with
        | nil => exact ⟨[],rfl⟩
        | cons X L ih =>
          obtain ⟨i,_,rfl⟩ := hL X (List.mem_cons_self ..)
          obtain ⟨l,rfl⟩ := ih (fun A hA => hL A (.tail _ hA))
          exact ⟨e i :: l,rfl⟩
      obtain ⟨l,rfl⟩ := he
      rw [Matrix.one_mul]
      exact hf.correction_prod_zero h l (by simpa using hlen)
  have he := component_norm_le hr hcomp
    ⟨hu.one,hu.proj h,fun i => hz h (e i),fun i => by
      simpa only [inverseSites,z,one_smul] using hu.centered h (e i)⟩
  simpa [arrayNorm,componentProduct,longProduct,B,frob] using he

end Sites
end SimApprox.Products
end
end

module

public import SimApprox.Products.Projection

/-! # Reality of the simultaneous coefficient

The site inverses are paired by conjugation. Summing over the permutation
of components before forming a long product yields a real dual matrix at
each site.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products
open scoped ComplexConjugate

variable {r d : ℕ} {ι H α E κ : Type}

namespace Sites

variable {F : Sites ι α H r}

private def starM : Mat r →+* Mat r := (starRingEnd ℂ).mapMatrix

private theorem starM_smul (z : ℂ) (M : Mat r) :
    starM (z • M) = conj z • starM M := Matrix.map_smul' _ _ _ (map_mul _)

theorem block_real (hb : ∀ i a, (F.B i a).map (starRingEnd ℂ) = F.B i a)
    (e : Fin d → ι) (a : Fin d → α) :
    (F.block e a).map (starRingEnd ℂ) = F.block e a := by
  unfold block longProduct
  rw [← RingHom.mapMatrix_apply,map_list_prod,List.map_ofFn]
  simp only [Function.comp_def,RingHom.mapMatrix_apply,hb]

/-- A conjugation-compatible family of primary projections and weights. -/
structure RealData (F : Sites ι α H r) (σ : Equiv.Perm H) : Prop where
  proj : ∀ h, (F.P h).map (starRingEnd ℂ) = F.P (σ h)
  weight : ∀ h i a, conj (F.w h i a) = F.w (σ h) i a
  site : ∀ i a, (F.B i a).map (starRingEnd ℂ) = F.B i a

variable [Fintype H] [Fintype α] {σ : Equiv.Perm H}

theorem RealData.invJ (h : F.RealData σ) (hf : F.Valid) (g : H) (i : ι) :
    (F.invJ g i).map (starRingEnd ℂ) = F.invJ (σ g) i := by
  have hp : starM (F.P g) = F.P (σ g) := h.proj g
  have hb (a) : starM (F.B i a) = F.B i a := h.site i a
  have hj : starM (F.J g i) = F.J (σ g) i := by
    rw [hf.J_eq,hf.J_eq,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [starM_smul,map_mul,hb,hp,h.weight]
  have hk : starM (F.K g i) = F.K (σ g) i := by
    rw [J,J,map_add,hp] at hj
    exact add_left_cancel hj
  change starM (F.invJ g i) = _
  simp only [Sites.invJ,map_mul,map_sum,map_pow,map_neg,hk,hp]

theorem RealData.dual_site (h : F.RealData σ) (hf : F.Valid) (i : ι) (a : α) :
    (F.dual.B i a).map (starRingEnd ℂ) = F.dual.B i a := by
  change starM (∑ g, conj (F.w g i a) • F.invJ g i) =
    ∑ g, conj (F.w g i a) • F.invJ g i
  rw [map_sum,← Equiv.sum_comp σ (fun g => conj (F.w g i a) • F.invJ g i)]
  apply Finset.sum_congr rfl
  intro g _
  rw [starM_smul,h.weight,show starM (F.invJ g i) = F.invJ (σ g) i from h.invJ hf g i]

theorem RealData.coefficient (h : F.RealData σ) (hf : F.Valid) (e : Fin d → ι)
    (X : (Fin d → α) → Rows E r) (hx : ∀ a, (X a).map (starRingEnd ℂ) = X a) :
    (F.coefficient e X).map (starRingEnd ℂ) = F.coefficient e X := by
  have hterm (a : Fin d → α) : (X a * F.dual.block e a).map (starRingEnd ℂ) =
      X a * F.dual.block e a := by
    rw [Matrix.map_mul,hx,block_real (h.dual_site hf)]
  ext i j
  simp only [Sites.coefficient,contractRows,Matrix.map_apply,Matrix.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun a _ => congrArg (fun M => M i j) (hterm a)

end Sites

variable [Fintype κ] [Fintype H] [Fintype α] [DecidableEq α]
    {T : κ → Mat r} {P : H → Mat r} {lam : H → κ → ℂ}
    {c : ι → α → κ → ℂ} {σ : Equiv.Perm H}

theorem normalized_real (a₀ : α) (ht : ∀ l i j, (T l i j).im = 0)
    (hc : ∀ i a l, (c i a l).im = 0)
    (hl : ∀ g l, conj (lam g l) = lam (σ g) l)
    (hp : ∀ g, (P g).map (starRingEnd ℂ) = P (σ g)) :
    (normalizedSites T lam P c a₀).RealData σ := by
  have hcr (i a l) := Complex.conj_eq_iff_im.mpr (hc i a l)
  have hm (i) := primaryEval_conj lam (c i) a₀ σ hl (hcr i)
  have hs (i a) : (primarySlice T (c i) a₀ a).map (starRingEnd ℂ) =
      primarySlice T (c i) a₀ a := by
    by_cases ha : a = a₀
    · rw [ha,primarySlice_base,← RingHom.mapMatrix_apply,map_one]
    ext b t
    simp only [primarySlice,ite_eq_right ha,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,map_sum,map_mul,hcr]
    exact Finset.sum_congr rfl fun l _ => congrArg (c i a l * ·)
      (Complex.conj_eq_iff_im.mpr (ht l b t))
  refine ⟨hp,fun g i => primaryWeight_conj σ (hm i) g,fun i a => ?_⟩
  simp only [normalizedSites,primaryB,Matrix.map_mul,hs,primaryD_real σ hp (hm i)]

theorem normalized_coefficient_real [DecidableEq H] (a₀ : α) (hr : 0 < r)
    (hs : Laws T lam P) (ht : ∀ l i j, (T l i j).im = 0)
    (hc : ∀ i a l, (c i a l).im = 0)
    (hl : ∀ g l, conj (lam g l) = lam (σ g) l)
    (hp : ∀ g, (P g).map (starRingEnd ℂ) = P (σ g))
    (e : Fin d → ι) (X : (Fin d → α) → Rows E r)
    (hx : ∀ a i j, (X a i j).im = 0) :
    ∀ i j, (((normalizedSites T lam P c a₀).coefficient e X) i j).im = 0 := by
  have he := (normalized_real a₀ ht hc hl hp).coefficient (normalized_valid hr hs c a₀) e X
    (fun a => Matrix.ext fun i j => Complex.conj_eq_iff_im.mpr (hx a i j))
  exact fun i j => Complex.conj_eq_iff_im.mp (congrArg (fun M => M i j) he)

end SimApprox.Products
end
end

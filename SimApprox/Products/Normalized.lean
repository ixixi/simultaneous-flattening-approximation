module

public import SimApprox.Products.Uniform
public import SimApprox.Algebra.Normalize
public import SimApprox.Algebra.Transport
import Mathlib.Algebra.Algebra.Operations

/-! # The normalized slices satisfy the hypotheses of the product bound

Use only the polynomial identities for the projections and centered
generators. These remain available after a perturbation even in the
absence of a common triangularizing basis or separated characters.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products
open Matrix

variable {r : ℕ} {H κ ι α : Type} [Fintype κ]

/-- The polynomial equations on the primary variables used by the product
argument. Orthogonality is algebraic and no adjoints occur. -/
structure Laws [Fintype H] [DecidableEq H] (T : κ → Mat r) (lam : H → κ → ℂ)
    (P : H → Mat r) : Prop where
  mul : ∀ h g, P h * P g = if h = g then P h else 0
  sum : ∑ h, P h = 1
  comm : ∀ h a, Commute (P h) (T a)
  mixed : ∀ h (l : Fin r → κ), (List.ofFn fun i => T (l i) - lam h (l i) • 1).prod * P h = 0

omit [Fintype κ] in
theorem laws_of_primary [Fintype H] [DecidableEq H] {T : κ → Mat r} {lam : H → κ → ℂ}
    {P : H → Mat r} (h : PrimaryDecomposition T lam P) : Laws T lam P := by
  obtain ⟨_,_,_,hm,hs,hc,hz⟩ := h
  exact ⟨hm,hs,hc,hz⟩

private theorem combinations_killed (K : κ → Mat r) (P : Mat r)
    (hp : P * P = P) (hc : ∀ k, Commute P (K k)) (L : List (Mat r))
    (hL : ∀ X ∈ L, ∃ c : κ → ℂ, X = (∑ k, c k • K k) * P)
    (A : Mat r) (ha : ∀ l : Fin L.length → κ, A * ((List.ofFn fun i => K (l i)).prod * P) = 0) :
    A * (L.prod * P) = 0 := by
  induction L generalizing A with
  | nil => simpa using ha Fin.elim0
  | cons X L ih =>
    rw [List.prod_cons, Matrix.mul_assoc X, ← Matrix.mul_assoc A]
    apply ih (fun Y hY => hL _ (.tail _ hY))
    intro l
    obtain ⟨c,rfl⟩ := hL X (List.mem_cons_self ..)
    let M := (List.ofFn fun i => K (l i)).prod
    have hpm : Commute P M := by
      apply Commute.list_prod_right
      intro B hB
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hB
      exact hc _
    have he : P * (M * P) = M * P := by
      rw [← Matrix.mul_assoc, hpm.eq, Matrix.mul_assoc, hp]
    change A * ((∑ k, c k • K k) * P) * (M * P) = 0
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ P, he, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro k _
    have h := ha (Fin.cons k l)
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons] at h
    rw [Matrix.smul_mul, mul_smul_comm, ← Matrix.mul_assoc _ M, h, smul_zero]

/-- Mixed vanishing extends to any r linear combinations with the common
projection on the right. -/
theorem combinations_zero (hr : 0 < r) (K : κ → Mat r) (P : Mat r)
    (hp : P * P = P) (hc : ∀ k, Commute P (K k))
    (hz : ∀ l : Fin r → κ, (List.ofFn fun i => K (l i)).prod * P = 0)
    (L : List (Mat r)) (hL : ∀ X ∈ L, ∃ c : κ → ℂ, X = (∑ k, c k • K k) * P)
    (hlen : L.length = r) : L.prod = 0 := by
  have he : L.prod * P = L.prod := by
    induction L using List.reverseRecOn with
    | nil => simp at hlen; omega
    | append_singleton L X _ =>
      obtain ⟨c,hx⟩ := hL X (by simp)
      have he : X * P = X := by rw [hx, Matrix.mul_assoc, hp]
      rw [List.prod_append,List.prod_singleton,Matrix.mul_assoc,he]
  rw [← he, ← Matrix.one_mul (L.prod * P)]
  apply combinations_killed K P hp hc L hL
  rw [hlen]
  intro l
  rw [Matrix.one_mul,hz]

variable [Fintype H] [Fintype α] [DecidableEq α]

/-- The arrays in equation (7), in the original basis. -/
def normalizedSites (T : κ → Mat r) (lam : H → κ → ℂ) (P : H → Mat r)
    (c : ι → α → κ → ℂ) (a₀ : α) : Sites ι α H r where
  B i := primaryB P (primaryEval lam (c i) a₀) (primarySlice T (c i) a₀)
  P := P
  w h i := primaryWeight (primaryEval lam (c i) a₀) h
  N h i a := primaryN P (primaryEval lam (c i) a₀) (primarySlice T (c i) a₀) a h

variable {T : κ → Mat r} {lam : H → κ → ℂ} {P : H → Mat r}

omit [Fintype H] in
theorem normalized_centered_span (c : ι → α → κ → ℂ) (a₀ : α) (h : H) (i : ι) (a : α) :
    ∃ u : κ → ℂ, primaryN P (primaryEval lam (c i) a₀) (primarySlice T (c i) a₀) a h =
      (∑ l, u l • (T l - lam h l • 1)) * P h := by
  by_cases he : a = a₀
  · exact ⟨fun _ => 0,by simp [primaryN,he,primaryEval_base,primarySlice_base]⟩
  let s := (primaryScale (primaryEval lam (c i) a₀) h : ℂ)⁻¹
  refine ⟨fun l => s * c i a l, ?_⟩
  have heq : primarySlice T (c i) a₀ a - primaryEval lam (c i) a₀ h a • 1 =
      ∑ l, c i a l • (T l - lam h l • (1 : Mat r)) := by
    simp only [primarySlice,primaryEval,ite_eq_right he,Finset.sum_smul,smul_sub,
      Finset.sum_sub_distrib,smul_smul]
  rw [primaryN, heq, ← Matrix.smul_mul, Finset.smul_sum]
  simp only [smul_smul,s]

variable [DecidableEq H]

theorem normalized_valid (hr : 0 < r) (hl : Laws T lam P)
    (c : ι → α → κ → ℂ) (a₀ : α) : (normalizedSites T lam P c a₀).Valid := by
  have hi (h) : P h * P h = P h := by simp [hl.mul]
  refine ⟨hl.sum,hi,?_,fun h i a => primaryB_mul_proj hl.mul _ _ a h,?_,?_⟩
  · intro h i a
    let M := primarySlice T (c i) a₀ a
    let m := primaryEval lam (c i) a₀
    have hm : Commute (P h) M := by
      apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute (primarySlice_mem T (c i) a₀ a)
      rintro _ ⟨l,rfl⟩
      exact hl.comm _ _
    have hd : Commute (P h) (primaryD P m) := by
      show P h * primaryD P m = primaryD P m * P h
      rw [primaryD, proj_mul_primaryCombination hl.mul, primaryCombination_mul_proj hl.mul]
    exact hm.mul_right hd
  · intro h i
    change vecNorm (primaryWeight (primaryEval lam (c i) a₀) h) = 1
    rw [vecNorm, primaryWeight_unit a₀ (primaryEval_base _ _ _), Real.sqrt_one]
  · intro h L hL hlen
    apply combinations_zero hr (fun l => T l - lam h l • 1) (P h) (hi h)
      (fun l => (hl.comm h l).sub_right ((Commute.one_right _).smul_right _)) (hl.mixed h) L _ hlen
    intro X hX
    obtain ⟨i,a,rfl⟩ := hL X hX
    exact normalized_centered_span c a₀ h i a

end SimApprox.Products
end
end

module

public import SimApprox.Algebra.Decomposition
public import SimApprox.Cut.Local
public import SimApprox.Scale.Uniform

/-! # Recovering the primary projections after repair

A Bézout identity separates two distinct characters. Multiplying the
pairwise separators recovers a projection in the generated algebra
without any choice of a new triangularizing basis.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Polynomial Matrix Filter

variable {r : ℕ} {H κ : Type} [Fintype H] [DecidableEq H]
  {T : κ → Matrix (Fin r) (Fin r) ℂ} {lam : H → κ → ℂ}
  {P : H → Matrix (Fin r) (Fin r) ℂ} {ρ : ℕ → ℝ}

omit [Fintype H] [DecidableEq H] in
theorem primary_pair_separator (hinj : Function.Injective lam)
    (hp : ∀ h a, (T a - lam h a • 1) ^ r * P h = 0) (h g : H) (hg : h ≠ g) :
    ∃ Q ∈ Algebra.adjoin ℂ (Set.range T), Q * P h = P h ∧ Q * P g = 0 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (hinj.ne hg)
  have he := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ha).isUnit
  obtain ⟨u,v,huv⟩ := he.pow (m := r) (n := r)
  let q := v * (X - C (lam g a))^r
  refine ⟨aeval (T a) q,Algebra.adjoin_mono
    (Set.singleton_subset_iff.mpr (Set.mem_range_self a)) (aeval_mem_adjoin_singleton ℂ _),?_,?_⟩
  · have hid := congrArg (fun w => aeval (T a) w * P h) huv
    change aeval (T a) (u * (X - C (lam h a))^r + q) * P h = aeval (T a) 1 * P h at hid
    rw [map_add,map_mul,map_pow,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
      Matrix.add_mul,Matrix.mul_assoc,hp,mul_zero,zero_add,map_one,Matrix.one_mul] at hid
    exact hid
  · unfold q
    rw [map_mul,map_pow,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
      Matrix.mul_assoc,hp,mul_zero]

theorem recovered_projection_mem (hinj : Function.Injective lam)
    (hc : ∀ h a, Commute (P h) (T a)) (hs : ∑ h, P h = 1)
    (hm : ∀ h (l : Fin r → κ),
      (List.ofFn fun i => T (l i) - lam h (l i) • 1).prod * P h = 0) (h : H) :
    P h ∈ Algebra.adjoin ℂ (Set.range T) := by
  have hp := primary_power_zero T lam P hm
  have aux (s : Finset H) (h₀ : h ∉ s) : ∃ Q ∈ Algebra.adjoin ℂ (Set.range T),
      Q * P h = P h ∧ ∀ g ∈ s, Q * P g = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_mem _,Matrix.one_mul _,by simp⟩
    | @insert g s _ ih =>
      obtain ⟨hne,h₀'⟩ := not_or.mp (mt Finset.mem_insert.mpr h₀)
      obtain ⟨Q,hQ,hfix,hkill⟩ := ih h₀'
      obtain ⟨R,hR,hRfix,hRkill⟩ := primary_pair_separator hinj hp h g hne
      refine ⟨R*Q,mul_mem hR hQ,by rw [Matrix.mul_assoc,hfix,hRfix],?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · have hcomm : Commute Q (P b) := by
          clear hfix hkill
          refine Commute.symm ?_
          induction hQ using Algebra.adjoin_induction with
          | mem x hx => obtain ⟨a,rfl⟩ := hx; exact hc _ a
          | algebraMap z => exact Algebra.commute_algebraMap_right _ _
          | add x y _ _ hx hy => exact hx.add_right hy
          | mul x y _ _ hx hy => exact hx.mul_right hy
        rw [Matrix.mul_assoc,hcomm.eq,← Matrix.mul_assoc,hRkill,zero_mul]
      rw [Matrix.mul_assoc,hkill b hb,mul_zero]
  obtain ⟨Q,hQ,hfix,hkill⟩ := aux (Finset.univ.erase h) (Finset.notMem_erase _ _)
  have he : Q = P h := by
    rw [← Matrix.mul_one Q,← hs,Finset.mul_sum,
      Finset.sum_eq_single_of_mem h (Finset.mem_univ h) (fun b _ hb =>
        hkill b (Finset.mem_erase.mpr ⟨hb,Finset.mem_univ b⟩)),hfix]
  exact he ▸ hQ

end SimApprox
end
end

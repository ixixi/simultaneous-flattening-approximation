module

public import SimApprox.Products.Inverse

/-! # Dual sites for the oblique projections

Sum the component inverses against local unit vectors. With a single
constant label this gives the inverse products. With the conjugated
weights it gives the contraction matrices for the oblique projections.
Both choices satisfy the hypotheses of the same product bound.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products
open scoped ComplexConjugate

variable {r : ℕ} {ι α β H κ : Type} [Fintype H] [Fintype α] [DecidableEq H]

theorem normalized_commuting [Fintype κ] [DecidableEq α]
    {T : κ → Mat r} {lam : H → κ → ℂ} {P : H → Mat r}
    (hr : 0 < r) (hl : Laws T lam P) (ht : ∀ a b, Commute (T a) (T b))
    (c : ι → α → κ → ℂ) (a₀ : α) : (normalizedSites T lam P c a₀).Commuting := by
  let F := normalizedSites T lam P c a₀
  have hf : F.Valid := normalized_valid hr hl c a₀
  refine ⟨hf,hl.mul,?_⟩
  intro i a j b
  let M := fun i a => primarySlice T (c i) a₀ a
  let D := fun i => primaryD P (primaryEval lam (c i) a₀)
  have hgen (l) : Commute (T l) (M j b) := by
    apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute (primarySlice_mem T (c j) a₀ b)
    rintro _ ⟨k,rfl⟩
    exact ht l k
  have hD (X : Mat r) (i : ι) (hx : ∀ h, Commute X (P h)) : Commute X (D i) :=
    Commute.sum_right _ _ _ fun h _ => (hx h).smul_right _
  have hB (l) : Commute (T l) (F.B j b) :=
    (hgen l).mul_right (hD _ j fun h => (hl.comm h l).symm)
  have hM : Commute (M i a) (F.B j b) := by
    apply Commute.symm
    apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute (primarySlice_mem T (c i) a₀ a)
    rintro _ ⟨l,rfl⟩
    exact (hB l).symm
  exact hM.mul_left (hD _ i (fun h => (hf.comm h j b).symm)).symm

namespace Sites

variable (F : Sites ι α H r)

def inverseSites (z : H → ι → β → ℂ) : Sites ι β H r where
  B i a := ∑ h, z h i a • F.invJ h i
  P := F.P
  w := z
  N h i a := z h i a • F.correction h i

def dual : Sites ι α H r := F.inverseSites (fun h i a => conj (F.w h i a))

variable {F}

theorem Commuting.invJ_mul_proj (hf : F.Commuting) (h g : H) (i : ι) :
    F.invJ h i * F.P g = if h = g then F.invJ h i else 0 := by
  rw [invJ,Matrix.mul_assoc,hf.orth]
  split <;> simp

theorem Commuting.inverseSites_mul_proj (hf : F.Commuting) (z : H → ι → β → ℂ)
    (h : H) (i : ι) (a : β) :
    (F.inverseSites z).B i a * F.P h = z h i a • F.invJ h i := by
  simp only [inverseSites,Finset.sum_mul,Matrix.smul_mul,hf.invJ_mul_proj]
  rw [Finset.sum_eq_single_of_mem h (Finset.mem_univ _)]
  · simp
  · intro g _ hg
    simp [hg]

theorem Commuting.inverseSites_comm (hf : F.Commuting) (z : H → ι → β → ℂ)
    (i : ι) (a : α) (j : ι) (b : β) :
    Commute (F.B i a) ((F.inverseSites z).B j b) :=
  Commute.sum_right _ _ _ fun h _ => (hf.b_invJ i a h j).smul_right _

private theorem prod_scaled {A : Type} (L : List A) (f : A → ℂ) (M : A → Mat r) :
    (L.map fun a => f a • M a).prod = (L.map f).prod • (L.map M).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.prod_cons,ih,Matrix.smul_mul,mul_smul_comm,smul_smul]
    rw [mul_comm (L.map f).prod]

theorem Commuting.inverseSites_valid [Fintype β] (hf : F.Commuting) (z : H → ι → β → ℂ)
    (hz : ∀ h i, vecNorm (z h i) = 1) : (F.inverseSites z).Commuting := by
  refine ⟨⟨hf.sum,hf.idem,?_,?_,hz,?_⟩,hf.orth,?_⟩
  · intro h i a
    exact Commute.sum_right _ _ _ fun g _ => (hf.p_invJ h g i).smul_right _
  · intro h i a
    rw [show (F.inverseSites z).P h = F.P h from rfl, hf.inverseSites_mul_proj]
    simp only [inverseSites,correction,smul_sub]
    abel
  · intro h L hm hl
    have he : ∃ l : List (ι × β), L = l.map (fun p => z h p.1 p.2 • F.correction h p.1) := by
      clear hl
      induction L with
      | nil => exact ⟨[],rfl⟩
      | cons A L ih =>
        obtain ⟨i,a,rfl⟩ := hm A (List.mem_cons_self ..)
        obtain ⟨l,rfl⟩ := ih (fun X hx => hm X (.tail _ hx))
        exact ⟨(i,a)::l,rfl⟩
    obtain ⟨l,rfl⟩ := he
    have hl' : (l.map Prod.fst).length = r := by simpa using hl
    have hn := hf.correction_prod_zero h _ hl'
    rw [List.map_map] at hn
    rw [prod_scaled l (fun p => z h p.1 p.2) (fun p => F.correction h p.1)]
    exact (congrArg ((l.map fun p => z h p.1 p.2).prod • ·) hn).trans (smul_zero _)
  · intro i a j b
    exact Commute.sum_left _ _ _ fun h _ =>
      (Commute.sum_right _ _ _ fun g _ => (hf.invJ_invJ h g i j).smul_right _).smul_left _

theorem Commuting.dual_valid (hf : F.Commuting) : F.dual.Commuting := by
  refine hf.inverseSites_valid _ (fun h i => ?_)
  simpa only [vecNorm,RCLike.norm_conj] using hf.unit h i

theorem Commuting.b_dual (hf : F.Commuting) (i : ι) (a : α) (j : ι) (b : α) :
    Commute (F.B i a) (F.dual.B j b) := hf.inverseSites_comm _ i a j b

/-- The contraction followed by restoration fixes every array of the
form a ↦ X Bᵢ,ₐ. -/
theorem Commuting.resolution (hf : F.Commuting) (i : ι) :
    ∑ a, F.B i a * F.dual.B i a = 1 := by
  simp only [dual,inverseSites,Finset.mul_sum,mul_smul_comm]
  rw [Finset.sum_comm, ← hf.sum]
  apply Finset.sum_congr rfl
  intro h _
  calc
    _ = (∑ a, conj (F.w h i a) • (F.B i a * F.P h)) * F.invJ h i := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Matrix.smul_mul, Matrix.mul_assoc, hf.toValid.invJ_left]
    _ = _ := by rw [← hf.toValid.J_eq, hf.toValid.J_mul_invJ]

end Sites
end SimApprox.Products
end
end

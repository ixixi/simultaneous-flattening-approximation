module

public import SimApprox.Products.Single

/-! # Simultaneous slice relations

The number of sites and the type indexing the remaining rows may vary.
The input error at each site is measured in the full Frobenius norm of
all rows and all label assignments.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products
open Filter

variable {ρ : ℕ → ℝ} {r : ℕ} {I E : ℕ → Type} {d : ℕ → ℕ}
  {H κ α : Type} [Fintype α] [Fintype H] [DecidableEq H] [∀ j, Fintype (E j)]

/-- A single coefficient matrix suffices when each site separately admits a
nearby exact model. The witness for one site may be unrelated to the others. -/
theorem simultaneous_rows (hρ : IsScale ρ) (hr : 0 < r)
    (hd : Moderate ρ (fun j => (d j : ℝ))) (F : (j : ℕ) → Sites (I j) α H r)
    (hf : ∀ j, (F j).Commuting) {C : ℕ → ℝ} (hC : Moderate ρ C)
    (hb : ∀ j, (F j).Bounded (C j)) (e : (j : ℕ) → Fin (d j) → I j)
    (X : (j : ℕ) → (Fin (d j) → α) → Rows (E j) r)
    (hx : Moderate ρ (fun j => rowNorm (X j)))
    (Y : (j : ℕ) → Fin (d j) → (Fin (d j) → α) → Rows (E j) r)
    (hy : ∀ j i a, ∃ V : Rows (E j) r, ∀ x,
      Y j i (Function.update a i x) = V * (F j).B (e j i) x)
    (hxy : UniformSmall ρ (fun j i => rowNorm (X j - Y j i))) :
    Moderate ρ (fun j => frob ((F j).coefficient (e j) (X j))) ∧
      Small ρ (fun j => rowNorm (X j - (F j).project (e j) (X j))) := by
  let m (j) := d j + 1
  let b (j) := Sites.bound (Fintype.card H) r (m j) (C j)
  let c (j) := Sites.bound (Fintype.card H) r (m j) (Sites.inverseBound r (C j))
  let u (j) (i : Fin (d j)) := rowNorm (X j - Y j i)
  let ε := maxAbs u
  let δ (j) := ε j + ε j * c j * b j
  have hm : Moderate ρ (fun j => (m j : ℝ)) := by
    simpa only [m,Nat.cast_add,Nat.cast_one] using hd.add (moderate_const hρ 1) hρ
  have h₁ : Moderate ρ b := moderate_bound hρ hm hC _ _
  have h₂ : Moderate ρ c := moderate_bound hρ hm (Sites.moderate_inverseBound hρ hC r) _ _
  have hε : Small ρ ε := (uniformSmall_iff_maxAbs hρ).mp hxy
  have hδ : Small ρ δ := hε.add ((hε.mul_moderate h₂ hρ).mul_moderate h₁ hρ) hρ
  have hlocal (j) (i : Fin (d j)) :
      rowNorm (X j - (F j).projectAt (e j) i (X j)) ≤ δ j := by
    apply (hf j).projectAt_defect_le _ _ _ (Y j i) (hy j i)
      ((le_abs_self _).trans (le_maxAbs u j i))
    · rw [← Sites.single_block]
      exact Sites.block_norm_le hr (hf j).toValid (hb j) (Nat.succ_pos _) _
    · rw [← Sites.single_block]
      exact Sites.block_norm_le hr (hf j).dual_valid.toValid
        ((hf j).toValid.dual_bounded (hb j)) (Nat.succ_pos _) _
  have h (j) := (hf j).simultaneous hr (hb j) (Nat.le_succ (d j)) (e j) (X j) (hlocal j)
  constructor
  · apply (hx.mul h₂ hρ).mono hρ
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (frob_nonneg _)]
    exact (h j).1.trans (le_abs_self _)
  · apply (((hδ.mul_moderate h₂ hρ).mul_moderate h₁ hρ).mul_moderate hd hρ).mono
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (rowNorm_nonneg _),mul_comm _ (d j : ℝ)]
    exact (h j).2.trans (le_abs_self _)

variable {ι A : Type}

/-- At the selected site, take the base slice and multiply by the prescribed
matrix. All other labels remain unchanged. -/
def fromBase {s : ℕ} (X : (Fin s → α) → Rows A r) (i : Fin s) (a₀ : α)
    (M : α → Mat r) (a : Fin s → α) : Rows A r :=
  X (Function.update a i a₀) * M (a i)

variable [∀ j, Fintype (I j)] [Fintype κ] [DecidableEq α]
  {T : ℕ → κ → Mat r} {P : ℕ → H → Mat r} {lam : ℕ → H → κ → ℂ}
  {c : (j : ℕ) → I j → α → κ → ℂ}

/-- Normalized form of the simultaneous slice lemma for a moderate primary
system. Its hypotheses on the sites use the original unnormalized matrices. -/
theorem simultaneous_slices (hρ : IsScale ρ) (hr : 0 < r)
    (hd : Moderate ρ (fun j => (d j : ℝ)))
    (hl : ∀ j, Laws (T j) (lam j) (P j))
    (hcomm : ∀ j a b, Commute (T j a) (T j b))
    (hc : ∀ a l, UniformModerate ρ (fun j i => ‖c j i a l‖))
    (ht : ∀ l b t, Moderate ρ (fun j => ‖T j l b t‖))
    (hlam : ∀ h l, Moderate ρ (fun j => ‖lam j h l‖))
    (hp : ∀ h b t, Moderate ρ (fun j => ‖P j h b t‖))
    (a₀ : α) (e : (j : ℕ) → Fin (d j) → I j)
    (X : (j : ℕ) → (Fin (d j) → α) → Rows (E j) r)
    (hx : Moderate ρ (fun j => rowNorm (X j)))
    (hxy : UniformSmall ρ (fun j i => rowNorm (X j -
      fromBase (X j) i a₀ (primarySlice (T j) (c j (e j i)) a₀)))) :
    let F := fun j => normalizedSites (T j) (lam j) (P j) (c j) a₀
    let C := fun j => (F j).coefficient (e j) (X j)
    Moderate ρ (fun j => frob (C j)) ∧
      Small ρ (fun j => rowNorm (X j - fun a => C j * (F j).block (e j) a)) := by
  intro F C
  have he (x : ℕ → ℂ) (h : Moderate ρ (fun j => ‖x j‖)) : Perturbation ρ x x :=
    ⟨h,by simpa only [sub_self,norm_zero] using small_zero hρ⟩
  have hs : StableSites ρ F F := stable_normalization hρ hc
    (fun l b t => he _ (ht l b t)) (fun h l => he _ (hlam h l))
    (fun h b t => he _ (hp h b t)) a₀
  obtain ⟨B,_,hB,_,hb,_,_⟩ := hs.envelopes hρ
  apply simultaneous_rows hρ hr hd F (fun j => normalized_commuting hr (hl j) (hcomm j) _ _)
    hB hb e X hx (fun j i => fromBase (X j) i a₀ (primarySlice (T j) (c j (e j i)) a₀)) _ hxy
  intro j i a
  apply normalized_rows (hl j) (c j) a₀ (e j i)
    (fun x => fromBase (X j) i a₀ (primarySlice (T j) (c j (e j i)) a₀)
      (Function.update a i x))
  refine ⟨X j (Function.update a i a₀),fun x => ?_⟩
  simp only [fromBase,Function.update_idem,Function.update_self]

end SimApprox.Products
end
end

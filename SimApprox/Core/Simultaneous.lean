module

public import SimApprox.Core.Tuple

/-! # Simultaneous repair of the primary data and all word kernels -/

@[expose] public section
noncomputable section
namespace SimApprox.CoreTuple
open Products Filter

variable {κ H E V ι : Type} [Fintype H] [DecidableEq H]
  [Finite κ] [Finite E] [Finite V] [Finite ι]
  {r : ℕ} {real : Prop} {π : Equiv.Perm H} {ρ : ℕ → ℝ}
  {R D : ι → Type} [∀ i, Finite (R i)] [∀ i, Finite (D i)]

/-- The smaller labels and the splitting maps are held fixed for the
entire sequence. The rank comparison may vary with both the cut and j. -/
theorem repair (hρ : IsScale ρ)
    (e : ∀ i, R i → D i → E) (p : ∀ i, R i → D i → V)
    (x : ℕ → CoreTuple κ H E V r)
    (hx : ∀ s, Moderate ρ (fun j => ‖(x j).pack s‖))
    (hv : ∀ j, (x j).Valid real π)
    (ha : ∀ h k, h ≠ k → ∃ a, Apart ρ (fun j => ‖(x j).lam h a - (x j).lam k a‖))
    (hnear : ∀ i, ∃ B : ℕ → Matrix (R i × Word κ (r^2)) (D i × Word κ (r^2)) ℂ,
      (∀ j, (B j).rank ≤ r) ∧ ∀ u v, Small ρ (fun j =>
        ‖wordKernel (x j).T (x j).C (x j).L (e i) (p i) u v - B j u v‖)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (y : ℕ → CoreTuple κ H E V r),
      (∀ s, Perturbation (ρ ∘ φ) (fun j => (x (φ j)).pack s) (fun j => (y j).pack s)) ∧
      (∀ j, (y j).Valid real π) ∧
      (∀ h k, h ≠ k → ∃ a, Apart (ρ ∘ φ) (fun j => ‖(y j).lam h a - (y j).lam k a‖)) ∧
      ∀ j i, (wordKernel (y j).T (y j).C (y j).L (e i) (p i)).rank ≤ r := by
  classical
  let F := fun t (z : Index κ H E V r → ℂ) =>
    primaryResidual real π (unpack z).T (unpack z).lam (unpack z).P t
  have ht : ∀ a, IsPolynomialMatrix (fun z : Index κ H E V r → ℂ => (unpack z).T a) :=
    fun a i k => IsComplexPolynomial.coord (σ := Index κ H E V r) (.inl (a,i,k))
  have hf : ∀ t, IsComplexPolynomial (F t) :=
    polynomial_primaryResidual real π (T := fun z => (unpack z).T)
      (P := fun z => (unpack z).P) (lam := fun z => (unpack z).lam) ht
      (fun h a => IsComplexPolynomial.coord (σ := Index κ H E V r) (.inr (.inl (h,a))))
      (fun h i k => IsComplexPolynomial.coord (σ := Index κ H E V r) (.inr (.inr (.inl (h,i,k)))))
  have hz (t) : Small ρ (fun j => ‖F t (x j).pack‖) := by
    have hh (j) : F t (x j).pack = 0 := (primaryResidual_zero_iff real π
      (x j).T (x j).lam (x j).P).mpr ⟨laws_of_primary (hv j).primary,(hv j).paired⟩ t
    simp only [hh,norm_zero]
    exact small_zero hρ
  have hs : ∀ s ∈ realVars real, Small ρ (fun j => ((x j).pack s).im) := by
    intro s h
    have hh j := (isReal_iff _ _).mp (hv j).base s h
    simp only [hh]
    exact small_zero hρ
  obtain ⟨φ,hφ,z,hdiff,hz',hcomm,hrank,hbase⟩ :=
    repair_word_kernels (T := fun z => (unpack z).T)
      (C := fun z => (unpack z).C) (L := fun z => (unpack z).L)
      hρ r F hf ht
      (fun b i => IsComplexPolynomial.coord (σ := Index κ H E V r) (.inr (.inr (.inr (.inl (b,i))))))
      (fun b i => IsComplexPolynomial.coord (σ := Index κ H E V r) (.inr (.inr (.inr (.inr (b,i))))))
      e p (fun j => (x j).pack) hx hz (fun a b j => (hv j).commute a b) hnear _ hs
  let y := fun j => unpack (z j)
  have hy (j) : Laws (y j).T (y j).lam (y j).P ∧
      (real → PrimaryReality π (y j).lam (y j).P) :=
    (primaryResidual_zero_iff _ _ _ _ _).mp (hz' j)
  have hq := hρ.subseq hφ
  have ha' (h k) (he : h ≠ k) : ∃ a, Apart (ρ ∘ φ)
      (fun j => ‖(x (φ j)).lam h a - (x (φ j)).lam k a‖) := by
    obtain ⟨a,h⟩ := ha h k he
    exact ⟨a,h.subseq hφ⟩
  have hm (h a) : Small (ρ ∘ φ) (fun j => ‖(y j).lam h a - (x (φ j)).lam h a‖) :=
    hdiff (.inr (.inl (h,a)))
  have hi := primary_persists hq (fun j => (y j).T) (fun j => (x (φ j)).lam)
    (fun j => (y j).lam) (fun j => (x (φ j)).P) (fun j => (y j).P)
    ha' hm (fun j => (hv _).primary.2.1) (fun j => (hv _).primary.2.2.1)
    (fun h i k => hdiff (.inr (.inr (.inl (h,i,k))))) (fun j => (hy j).1)
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp hi
  let f := fun j => j₀ + j
  have hfm : StrictMono f := fun _ _ hij => Nat.add_lt_add_left hij j₀
  refine ⟨φ ∘ f,hφ.comp hfm,y ∘ f,?_,?_,?_,fun j => hrank (f j)⟩
  · intro s
    refine ⟨(hx s).subseq (hφ.comp hfm),?_⟩
    simpa only [y,pack_unpack,Function.comp_def,norm_sub_rev (z _ s)] using
      (hdiff s).subseq hfm
  · intro j
    obtain ⟨hj,hp⟩ := hj₀ (f j) (Nat.le_add_right _ _)
    refine ⟨hcomm (f j),hj,hp,?_,(hy (f j)).2⟩
    rw [isReal_iff]
    simpa only [y,pack_unpack,Function.comp_apply] using hbase (f j)
  · intro h k he
    obtain ⟨a,hs⟩ := separation_persists hq _ (fun j => (y j).lam) ha' hm h k he
    exact ⟨a,hs.subseq hfm⟩

end SimApprox.CoreTuple
end
end

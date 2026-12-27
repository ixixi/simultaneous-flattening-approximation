module

public import SimApprox.Products.SliceErrors

/-! # The simultaneous model from a sequence of fitted local matrices -/

@[expose] public section
noncomputable section
namespace SimApprox.Products

variable {ρ ε η : ℕ → ℝ} {r n : ℕ} {I E : ℕ → Type} {g q : ℕ → ℕ}
  {H κ : Type} [Fintype H] [DecidableEq H] [Fintype κ]
  [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
  {A T : ℕ → κ → Mat r} {P : ℕ → H → Mat r} {lam : ℕ → H → κ → ℂ}
  {c : (j : ℕ) → I j → Fin n → κ → ℂ}

/-- The labels of the fitted matrices are ordered by e. The map site gives
their indices in Y. The map p intertwines both coordinate systems. A and T
denote the pivot generators before and after commuting correction. -/
theorem simultaneous_fitted (hρ : IsScale ρ) (hr : 0 < r)
    (hg : Moderate ρ (fun j => (g j : ℝ))) (a₀ : Fin n)
    (e : (j : ℕ) → Fin (g j) → I j)
    (p : (j : ℕ) → ((Fin (g j) → Fin n) × E j) ≃ FullIdx (fun _ : Fin (q j) => n))
    (site : (j : ℕ) → Fin (g j) → Fin (q j))
    (hp : ∀ j a b i x, p j (Function.update a i x,b) = Function.update (p j (a,b)) (site j i) x)
    (Y : (j : ℕ) → Matrix (FullIdx (fun _ : Fin (q j) => n)) (Fin r) ℂ)
    (M : (j : ℕ) → Fin (g j) → Fin n → Mat r)
    (hY : ∀ j, matrixSqF (Y j) ≤ 4)
    (hbase : ∀ j i, M j i a₀ = 1)
    (hε : Small ρ ε)
    (hfit : ∀ j i a, matrixSqF (siteSlice (Y j) (site j i) a -
      siteSlice (Y j) (site j i) a₀ * M j i a) ≤ ε j)
    (hc : ∀ a k, UniformModerate ρ (fun j i => ‖c j i a k‖))
    (hη : Small ρ η) (hm : ∀ j i a x y,
      ‖M j i a x y - ∑ k, A j k x y * c j (e j i) a k‖ ≤ η j)
    (ht : ∀ k x y, Small ρ (fun j => ‖A j k x y - T j k x y‖))
    (hl : ∀ j, Laws (T j) (lam j) (P j))
    (hcomm : ∀ j a b, Commute (T j a) (T j b))
    (hT : ∀ l b t, Moderate ρ (fun j => ‖T j l b t‖))
    (hlam : ∀ h l, Moderate ρ (fun j => ‖lam j h l‖))
    (hP : ∀ h b t, Moderate ρ (fun j => ‖P j h b t‖)) :
    let X := fun j => sliceRows (p j) (Y j)
    let F := fun j => normalizedSites (T j) (lam j) (P j) (c j) a₀
    let C := fun j => (F j).coefficient (e j) (X j)
    Moderate ρ (fun j => frob (C j)) ∧
      Small ρ (fun j => rowNorm (X j - fun a => C j * (F j).block (e j) a)) := by
  have hX := moderate_sliceRows p Y hρ hY
  have hce (a k) : UniformModerate ρ (fun j i => ‖c j (e j i) a k‖) := by
    obtain ⟨B,hB,h⟩ := hc a k
    exact ⟨B,hB,fun j i => h j (e j i)⟩
  have hN := uniform_primarySlice_error hρ a₀ M A T (fun j i => c j (e j i))
    hbase hce hη hm ht
  exact simultaneous_slices hρ hr hg hl hcomm hc hT hlam hP a₀ e _ hX
    (uniform_sliceRows p site hp Y hρ a₀ M
      (fun j i => primarySlice (T j) (c j (e j i)) a₀) hX hε hfit hN)

end SimApprox.Products
end
end

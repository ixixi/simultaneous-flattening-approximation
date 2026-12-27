module

public import SimApprox.Products.Bounds

/-! # Uniform bounds for all subproducts

A map from Fin d to the ambient sites describes the chosen sites in
their multiplication order. The same bounds apply to every map of
length at most m, even when some sites are repeated.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products

variable {r d m : ℕ} {ι α H : Type} [Fintype H] [Fintype α] {C δ : ℝ}

/-- All matrix and scalar factors of the primary expansion at the sites. -/
structure Sites (ι α H : Type) (r : ℕ) where
  B : ι → α → Mat r
  P : H → Mat r
  w : H → ι → α → ℂ
  N : H → ι → α → Mat r

namespace Sites

variable (F F' : Sites ι α H r)

/-- The empty array of sites gives the identity matrix at its unique label. -/
def block (e : Fin d → ι) := longProduct (fun i => F.B (e i))

structure Valid : Prop where
  sum : ∑ h, F.P h = 1
  idem : ∀ h, F.P h * F.P h = F.P h
  comm : ∀ h i a, Commute (F.P h) (F.B i a)
  decomp : ∀ h i a, F.B i a * F.P h = F.w h i a • F.P h + F.N h i a
  unit : ∀ h i, vecNorm (F.w h i) = 1
  nil : ∀ h (L : List (Mat r)), (∀ M ∈ L, ∃ i a, M = F.N h i a) →
    L.length = r → L.prod = 0

/-- A common envelope for all components and all sites. -/
structure Bounded (C : ℝ) : Prop where
  one : 1 ≤ C
  proj : ∀ h, √(matrixSqF (F.P h)) ≤ C
  centered : ∀ h i, arrayNorm (F.N h i) ≤ C

structure Close (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  proj : ∀ h, √(matrixSqF (F.P h-F'.P h)) ≤ δ
  weight : ∀ h i, vecNorm (F.w h i-F'.w h i) ≤ δ
  centered : ∀ h i, arrayNorm (F.N h i-F'.N h i) ≤ δ

variable {F F'}

theorem Valid.component (hf : F.Valid) (e : Fin d → ι) (h : H) :
    Component (fun i => F.B (e i)) (F.P h) (fun i => F.w h (e i)) (fun i => F.N h (e i)) := by
  refine ⟨hf.idem h,fun i => hf.comm h (e i), fun i => hf.decomp h (e i), ?_⟩
  intro L hL hl
  rw [Matrix.one_mul]
  apply hf.nil h L _ hl
  intro M hM
  obtain ⟨i,a,ha⟩ := hL M hM
  exact ⟨e i,a,ha⟩

theorem Valid.bounds (hf : F.Valid) (hb : F.Bounded C) (e : Fin d → ι) (h : H) :
    Bounds (F.P h) (fun i => F.w h (e i)) (fun i => F.N h (e i)) C :=
  ⟨hb.one, hb.proj h, fun i => hf.unit h (e i), fun i => hb.centered h (e i)⟩

omit [Fintype H] in
theorem Close.change (hc : F.Close F' δ) (e : Fin d → ι) (h : H) :
    Change (F.P h) (F'.P h) (fun i => F.w h (e i)) (fun i => F'.w h (e i))
      (fun i => F.N h (e i)) (fun i => F'.N h (e i)) δ :=
  ⟨hc.proj h, fun i => hc.weight h (e i), fun i => hc.centered h (e i)⟩

theorem Valid.block_eq_sum (hf : F.Valid) (e : Fin d → ι) :
    F.block e = ∑ h, componentProduct (fun i => F.B (e i)) (F.P h) := by
  funext a
  rw [Finset.sum_apply]
  simp only [componentProduct, ← Finset.mul_sum, hf.sum, Matrix.mul_one]
  rfl

def bound (t r m : ℕ) (C : ℝ) : ℝ := t * ((r : ℝ) * (((m : ℝ) + 1) ^ r * C ^ r))

private theorem cost_le (hc : 1 ≤ C) (hd : d ≤ m) :
    (Fintype.card H : ℝ) * componentBound d r C ≤ bound (Fintype.card H) r m C := by
  refine mul_le_mul_of_nonneg_left ((componentBound_le hc d r).trans ?_) (Nat.cast_nonneg _)
  have h0 := zero_le_one.trans hc
  gcongr

theorem block_norm_le (hr : 0 < r) (hf : F.Valid) (hb : F.Bounded C) (hd : d ≤ m)
    (e : Fin d → ι) : arrayNorm (F.block e) ≤ bound (Fintype.card H) r m C := by
  rw [hf.block_eq_sum e]
  refine (arrayNorm_sum_le _ _).trans (le_trans ?_ (cost_le (H := H) hb.one hd))
  have hx := Finset.sum_le_card_nsmul Finset.univ _ (componentBound d r C)
    (fun h _ => component_norm_le hr (hf.component e h) (hf.bounds hb e h))
  simpa only [Finset.card_univ,nsmul_eq_mul] using hx

theorem block_change_le (hr : 0 < r) (hf : F.Valid) (hf' : F'.Valid) (hb : F.Bounded C)
    (hb' : F'.Bounded C) (hc : F.Close F' δ) (hd : d ≤ m) (e : Fin d → ι) :
    arrayNorm (F.block e - F'.block e) ≤ errorFactor m δ * bound (Fintype.card H) r m C := by
  rw [hf.block_eq_sum e,hf'.block_eq_sum e,← Finset.sum_sub_distrib]
  apply (arrayNorm_sum_le _ _).trans
  have h0 := hc.nonneg
  have hx := Finset.sum_le_card_nsmul Finset.univ _ (errorFactor d δ * componentBound d r C)
    (fun h _ => component_change_le hr (hf.component e h) (hf'.component e h)
      (hf.bounds hb e h) (hf'.bounds hb' e h) (hc.change e h))
  rw [Finset.card_univ,nsmul_eq_mul,mul_left_comm] at hx
  refine hx.trans (mul_le_mul ?_ (cost_le (H := H) hb.one hd) ?_ ?_)
  · unfold errorFactor
    gcongr
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ => degreeBound_nonneg hb.one d k)
  · unfold errorFactor
    positivity

end Sites

variable {ρ : ℕ → ℝ} {I : ℕ → Type} {D : ℕ → ℕ} {c ε : ℕ → ℝ}

theorem moderate_bound (hρ : IsScale ρ) (hd : Moderate ρ (fun j => (D j : ℝ)))
    (hc : Moderate ρ c) (t r : ℕ) : Moderate ρ (fun j => Sites.bound t r (D j) (c j)) :=
  (moderate_const hρ t).mul ((moderate_const hρ r).mul
    (((hd.add (moderate_const hρ 1) hρ).pow hρ r).mul (hc.pow hρ r) hρ) hρ) hρ

/-- One moderate sequence bounds every subproduct at every index. -/
theorem uniform_products (hρ : IsScale ρ) (hr : 0 < r) (F : (j : ℕ) → Sites (I j) α H r)
    (hd : Moderate ρ (fun j => (D j : ℝ))) (hc : Moderate ρ c)
    (hf : ∀ j, (F j).Valid) (hb : ∀ j, (F j).Bounded (c j)) :
    ∃ b : ℕ → ℝ, Moderate ρ b ∧ ∀ j d, d ≤ D j → ∀ e : Fin d → I j,
      arrayNorm ((F j).block e) ≤ b j :=
  ⟨_,moderate_bound hρ hd hc (Fintype.card H) r,fun j _ h e =>
    Sites.block_norm_le hr (hf j) (hb j) h e⟩

/-- A single negligible sequence controls perturbations in the full
array norm for every subproduct of moderately bounded length. -/
theorem uniform_products_change (hρ : IsScale ρ) (hr : 0 < r)
    (F F' : (j : ℕ) → Sites (I j) α H r)
    (hd : Moderate ρ (fun j => (D j : ℝ))) (hc : Moderate ρ c) (he : Small ρ ε)
    (hf : ∀ j, (F j).Valid) (hf' : ∀ j, (F' j).Valid)
    (hb : ∀ j, (F j).Bounded (c j)) (hb' : ∀ j, (F' j).Bounded (c j))
    (hchange : ∀ j, (F j).Close (F' j) (ε j)) :
    ∃ b : ℕ → ℝ, Small ρ b ∧ ∀ j d, d ≤ D j → ∀ e : Fin d → I j,
      arrayNorm ((F j).block e - (F' j).block e) ≤ b j := by
  have hs : Small ρ (fun j => errorFactor (D j) (ε j)) := by
    simpa only [errorFactor,mul_comm] using he.mul_moderate (hd.add (moderate_const hρ 1) hρ) hρ
  exact ⟨_,hs.mul_moderate (moderate_bound hρ hd hc (Fintype.card H) r) hρ,
    fun j _ h e => Sites.block_change_le hr (hf j) (hf' j) (hb j) (hb' j) (hchange j) h e⟩

end SimApprox.Products
end
end

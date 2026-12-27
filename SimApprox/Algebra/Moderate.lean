module

public import SimApprox.Algebra.Separate
public import SimApprox.Poly.MatrixSystem
public import SimApprox.Poly.Stability

/-! # Moderate primary projections

Choose one fixed separating coordinate per pair of groups. Only the
reciprocals of the resulting differences require an apartness estimate.
All subsequent operations are fixed polynomial expressions in these
reciprocals and the original data.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Filter Polynomial

variable {ρ : ℕ → ℝ} {r : ℕ} {H κ : Type}

/-- Ordered products of a fixed list of polynomial matrices are polynomial. -/
theorem IsPolynomialMatrix.list_prod {σ ι m : Type*} [Fintype m] [DecidableEq m]
    {A : ι → (σ → ℂ) → Matrix m m ℂ} (hA : ∀ a, IsPolynomialMatrix (A a))
    (L : List ι) : IsPolynomialMatrix (fun x => (L.map fun a => A a x).prod) := by
  induction L with
  | nil => exact IsPolynomialMatrix.const 1
  | cons a L ih => exact (hA a).mul ih

/-- Real polynomial functional calculus is polynomial in the matrix entries. -/
theorem IsPolynomialMatrix.aeval_real {σ m : Type*} [Fintype m] [DecidableEq m]
    {M : (σ → ℂ) → Matrix m m ℂ} (hM : IsPolynomialMatrix M) (p : ℝ[X]) :
    IsPolynomialMatrix (fun x => aeval (M x) p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact IsPolynomialMatrix.const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n a ih =>
    simp only [pow_succ, ← mul_assoc, map_mul, aeval_X] at *
    exact ih.mul hM

/-- Fixed ordered products preserve entrywise moderate growth. -/
theorem moderate_matrix_list_prod (hρ : IsScale ρ)
    (T : ℕ → κ → Matrix (Fin r) (Fin r) ℂ)
    (ht : ∀ a i k, Moderate ρ (fun j => ‖T j a i k‖)) (L : List κ) :
    ∀ i k, Moderate ρ (fun j => ‖(L.map (T j)).prod i k‖) := by
  let A (a : κ) (x : κ × Fin r × Fin r → ℂ) := Matrix.of fun i k => x (a,i,k)
  have ha : ∀ a, IsPolynomialMatrix (A a) :=
    fun a i k => IsComplexPolynomial.coord (a,i,k)
  let t (j : ℕ) (u : κ × Fin r × Fin r) := T j u.1 u.2.1 u.2.2
  exact fun i k => (IsPolynomialMatrix.list_prod ha L i k).moderate (x := t) hρ
    (fun u => ht _ _ _)

/-- A fixed polynomial of a moderate matrix has moderate entries. -/
theorem moderate_matrix_aeval (hρ : IsScale ρ) (M : ℕ → Matrix (Fin r) (Fin r) ℂ)
    (hm : ∀ i k, Moderate ρ (fun j => ‖M j i k‖)) (p : ℝ[X]) :
    ∀ i k, Moderate ρ (fun j => ‖aeval (M j) p i k‖) := by
  let A (x : Fin r × Fin r → ℂ) := Matrix.of fun i k => x (i,k)
  have ha : IsPolynomialMatrix A := fun i k => IsComplexPolynomial.coord (i,k)
  let t (j : ℕ) (u : Fin r × Fin r) := M j u.1 u.2
  exact fun i k => (ha.aeval_real p i k).moderate (x := t) hρ (fun u => hm _ _)

/-- The normalizing denominator is the only non-polynomial operation
in a single factor. -/
theorem moderate_primaryFactor (hρ : IsScale ρ)
    (T : ℕ → κ → Matrix (Fin r) (Fin r) ℂ) (lam : ℕ → H → κ → ℂ)
    (sel : (h : H) → {b : H // h ≠ b} → κ)
    (ht : ∀ a i k, Moderate ρ (fun j => ‖T j a i k‖))
    (hl : ∀ h a, Moderate ρ (fun j => ‖lam j h a‖))
    (hs : ∀ h b, Apart ρ (fun j => ‖lam j h (sel h b) - lam j b.val (sel h b)‖)) :
    ∀ h b i k, Moderate ρ (fun j => ‖primaryFactor (T j) (lam j) sel h b i k‖) := by
  intro h b i k
  let a := sel h b
  let x (j : ℕ) : Fin 3 → ℂ :=
    ![T j a i k, lam j b.val a, (lam j h a - lam j b.val a)⁻¹]
  have hx (u) : Moderate ρ (fun j => ‖x j u‖) := by
    have hu : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    rcases hu with rfl|rfl|rfl
    · exact ht a i k
    · exact hl b.val a
    change Moderate ρ (fun j => ‖(lam j h a - lam j b.val a)⁻¹‖)
    simp only [norm_inv]
    exact (hs h b).moderate_inv hρ
  let c := (1 : Matrix (Fin r) (Fin r) ℂ) i k
  have he : IsComplexPolynomial (fun z : Fin 3 → ℂ => z 2 * (z 0 - z 1 * c)) :=
    (IsComplexPolynomial.coord 2).mul ((IsComplexPolynomial.coord 0).sub
      ((IsComplexPolynomial.coord 1).mul (IsComplexPolynomial.const _)))
  exact he.moderate hρ hx

variable [Fintype H] [DecidableEq H]

/-- Moderate bounds for the indicator separators with a fixed choice of coordinates. -/
theorem moderate_primarySeparator (hρ : IsScale ρ)
    (T : ℕ → κ → Matrix (Fin r) (Fin r) ℂ) (lam : ℕ → H → κ → ℂ)
    (sel : (h : H) → {b : H // h ≠ b} → κ)
    (ht : ∀ a i k, Moderate ρ (fun j => ‖T j a i k‖))
    (hl : ∀ h a, Moderate ρ (fun j => ‖lam j h a‖))
    (hs : ∀ h b, Apart ρ (fun j => ‖lam j h (sel h b) - lam j b.val (sel h b)‖)) :
    ∀ h i k, Moderate ρ (fun j => ‖primarySeparator (T j) (lam j) sel h i k‖) := by
  intro h
  exact moderate_matrix_list_prod hρ (fun j => primaryFactor (T j) (lam j) sel h)
    (moderate_primaryFactor hρ T lam sel ht hl hs h) Finset.univ.toList

/-- Moderate bounds for the primary projections before discarding any
finite initial portion of the sequence. -/
theorem moderate_primary_aeval (hρ : IsScale ρ)
    (T : ℕ → κ → Matrix (Fin r) (Fin r) ℂ) (lam : ℕ → H → κ → ℂ)
    (sel : (h : H) → {b : H // h ≠ b} → κ)
    (ht : ∀ a i k, Moderate ρ (fun j => ‖T j a i k‖))
    (hl : ∀ h a, Moderate ρ (fun j => ‖lam j h a‖))
    (hs : ∀ h b, Apart ρ (fun j => ‖lam j h (sel h b) - lam j b.val (sel h b)‖))
    (p : ℝ[X]) :
    ∀ h i k, Moderate ρ (fun j => ‖aeval (primarySeparator (T j) (lam j) sel h) p i k‖) :=
  fun h => moderate_matrix_aeval hρ (fun j => primarySeparator (T j) (lam j) sel h)
    (moderate_primarySeparator hρ T lam sel ht hl hs h) p

omit [DecidableEq H] in
/-- Pick a fixed separating label for each pair. Finiteness of the groups
makes the nonvanishing conditions simultaneous on a single tail. -/
theorem exists_apart_separating_index (hρ : IsScale ρ) (lam : ℕ → H → κ → ℂ)
    (hsep : ∀ h b, h ≠ b → ∃ a, Apart ρ (fun j => ‖lam j h a - lam j b a‖)) :
    ∃ sel : (h : H) → {b : H // h ≠ b} → κ,
      (∀ h b, Apart ρ (fun j => ‖lam j h (sel h b) - lam j b.val (sel h b)‖)) ∧
      ∀ᶠ j in atTop, Function.Injective (lam j) ∧
        ∀ h b, lam j h (sel h b) ≠ lam j b.val (sel h b) := by
  choose sel hs using fun (h : H) (b : {b : H // h ≠ b}) => hsep h b.val b.property
  have he : ∀ᶠ j in atTop, ∀ h b, lam j h (sel h b) ≠ lam j b.val (sel h b) := by
    refine eventually_all.mpr fun h => eventually_all.mpr fun b => ?_
    filter_upwards [(hs h b).eventually_ne hρ] with j hj
    exact sub_ne_zero.mp (norm_ne_zero_iff.mp hj)
  refine ⟨sel,hs,he.mono fun j hj => ⟨?_,hj⟩⟩
  intro h b heq
  by_contra hne
  exact hj h ⟨b,hne⟩ (congrFun heq _)

/-- The primary projections for a sequence of triangular commuting
generators have moderate entries. All primary identities hold on the
same tail, with the same groups and the same interpolating polynomial. -/
theorem moderate_primary_components (hρ : IsScale ρ) (hr : 0 < r)
    (g : Fin r → H) (hg : Function.Surjective g)
    (T : ℕ → κ → Matrix (Fin r) (Fin r) ℂ) (lam : ℕ → H → κ → ℂ)
    (ht : ∀ a i k, Moderate ρ (fun j => ‖T j a i k‖))
    (hl : ∀ h a, Moderate ρ (fun j => ‖lam j h a‖))
    (hsep : ∀ h b, h ≠ b → ∃ a, Apart ρ (fun j => ‖lam j h a - lam j b a‖))
    (hT : ∀ j a, (T j a).BlockTriangular id)
    (hL : ∀ j a i, T j a i i = lam j (g i) a)
    (hTT : ∀ j a b, Commute (T j a) (T j b)) :
    ∃ P : ℕ → H → Matrix (Fin r) (Fin r) ℂ,
      (∀ h i k, Moderate ρ (fun j => ‖P j h i k‖)) ∧
      ∀ᶠ j in atTop, Function.Injective (lam j) ∧ IsPrimarySystem g (T j) (lam j) (P j) := by
  obtain ⟨sel,hs,he⟩ := exists_apart_separating_index hρ lam hsep
  obtain ⟨p,hp,hq⟩ := primary_polynomial r
  refine ⟨fun j h => aeval (primarySeparator (T j) (lam j) sel h) p,
    moderate_primary_aeval hρ T lam sel ht hl hs p,?_⟩
  filter_upwards [he] with j hj
  exact ⟨hj.1,separated_primary_components hr hp hq g hg (T j) (lam j) sel hj.2
    (hT j) (hL j) (hTT j)⟩

end SimApprox
end
end

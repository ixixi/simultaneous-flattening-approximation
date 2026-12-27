module

public import SimApprox.Core.ExactRank
public import SimApprox.Core.Repair

/-! # Polynomial repair for the bounded word matrices

The two coordinate maps join the exceptional row and column labels.
They can use any fixed finite sets after relabelling, independently of the
number and dimensions of the regular sites. -/

@[expose] public section
noncomputable section
namespace SimApprox

variable {α E P I J : Type} {r : ℕ}

/-- The bounded matrix of equation (12) with arbitrary coordinate labels. -/
def wordKernel {K : Type} [Field K] (T : α → Matrix (Fin r) (Fin r) K)
    (C : Matrix E (Fin r) K) (L : Matrix P (Fin r) K)
    (e : I → J → E) (p : I → J → P) :
    Matrix (I × Word α (r^2)) (J × Word α (r^2)) K :=
  Matrix.of fun u v => dotProduct (C (e u.1 v.1))
    ((wordEval T u.2 * wordEval T v.2).mulVec (L (p u.1 v.1)))

theorem coreMatrix_eq_wordKernel {K : Type} [Field K] {d : ℕ} {m : Fin d → ℕ}
    {U V : Finset (Fin d)} (T : α → Matrix (Fin r) (Fin r) K)
    (C : Matrix (Coord m U) (Fin r) K) (L : Matrix (Coord m V) (Fin r) K)
    (S : Finset (Fin d)) :
    coreMatrix T C L S = wordKernel T C L
      (coreCoord (show U ⊆ V ∪ U from Finset.subset_union_right))
      (coreCoord (show V ⊆ V ∪ U from Finset.subset_union_left)) := rfl

variable {σ : Type*} {T : (σ → ℂ) → α → Matrix (Fin r) (Fin r) ℂ}
  {C : (σ → ℂ) → Matrix E (Fin r) ℂ} {L : (σ → ℂ) → Matrix P (Fin r) ℂ}

theorem polynomial_wordEval (hT : ∀ a, IsPolynomialMatrix (fun x => T x a))
    {s : ℕ} (w : Word α s) : IsPolynomialMatrix (fun x => wordEval (T x) w) := by
  unfold wordEval
  generalize List.ofFn w.2 = l
  induction l with
  | nil => exact IsPolynomialMatrix.const _
  | cons a l ih => exact (hT a).mul ih

theorem polynomial_wordKernel (hT : ∀ a, IsPolynomialMatrix (fun x => T x a))
    (hC : IsPolynomialMatrix C) (hL : IsPolynomialMatrix L) (e : I → J → E) (p : I → J → P) :
    IsPolynomialMatrix (fun x => wordKernel (T x) (C x) (L x) e p) := by
  intro u v
  let M := fun x => wordEval (T x) u.2 * wordEval (T x) v.2
  have hm : IsPolynomialMatrix M := (polynomial_wordEval hT u.2).mul (polynomial_wordEval hT v.2)
  let a := e u.1 v.1
  let b := p u.1 v.1
  refine IsComplexPolynomial.sum
    (f := fun i x => C x a i * ((M x).mulVec (L x b) i)) Finset.univ (fun i _ => ?_)
  exact (hC a i).mul (IsComplexPolynomial.sum
    (f := fun k x => M x i k * L x b k) Finset.univ (fun k _ => (hm i k).mul (hL b k)))

/-- Simultaneously repair all kernels, the commutators, the additional
polynomial equations and the real coordinates on a single subsequence.
The comparisons can be different for every cut and every term. -/
theorem repair_word_kernels {ρ : ℕ → ℝ} {τ ι : Type*}
    [Finite σ] [Finite τ] [Finite ι] [Finite α]
    {R D : ι → Type} [∀ i, Finite (R i)] [∀ i, Finite (D i)]
    (hρ : IsScale ρ) (n : ℕ) (F : τ → (σ → ℂ) → ℂ) (hF : ∀ t, IsComplexPolynomial (F t))
    (hT : ∀ a, IsPolynomialMatrix (fun x => T x a))
    (hC : IsPolynomialMatrix C) (hL : IsPolynomialMatrix L)
    (e : ∀ i, R i → D i → E) (p : ∀ i, R i → D i → P)
    (x : ℕ → σ → ℂ) (hx : ∀ s, Moderate ρ (fun j => ‖x j s‖))
    (hres : ∀ t, Small ρ (fun j => ‖F t (x j)‖))
    (hcomm : ∀ a b, ∀ j, Commute (T (x j) a) (T (x j) b))
    (hnear : ∀ i, ∃ B : ℕ → Matrix (R i × Word α (r^2)) (D i × Word α (r^2)) ℂ,
      (∀ j, (B j).rank ≤ n) ∧ ∀ u v, Small ρ (fun j =>
        ‖wordKernel (T (x j)) (C (x j)) (L (x j)) (e i) (p i) u v - B j u v‖))
    (S : Set σ) (hS : ∀ s ∈ S, Small ρ (fun j => (x j s).im)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (y : ℕ → σ → ℂ),
      (∀ s, Small (ρ ∘ φ) (fun j => ‖y j s - x (φ j) s‖)) ∧
      (∀ j t, F t (y j) = 0) ∧ (∀ j a b, Commute (T (y j) a) (T (y j) b)) ∧
      (∀ j i, (wordKernel (T (y j)) (C (y j)) (L (y j)) (e i) (p i)).rank ≤ n) ∧
      ∀ j s, s ∈ S → (y j s).im = 0 := by
  let G : τ ⊕ (α × α × Fin r × Fin r) → (σ → ℂ) → ℂ := Sum.elim F fun z u =>
    (T u z.1 * T u z.2.1 - T u z.2.1 * T u z.1) z.2.2.1 z.2.2.2
  have hg : ∀ t, IsComplexPolynomial (G t) := by
    rintro (t | ⟨a,b,i,k⟩)
    · exact hF t
    · exact (((hT a).mul (hT b)).sub ((hT b).mul (hT a))) i k
  have hs : ∀ t, Small ρ (fun j => ‖G t (x j)‖) := by
    rintro (t | ⟨a,b,i,k⟩)
    · exact hres t
    · have hz (j) : G (.inr (a,b,i,k)) (x j) = 0 := by
        change (T (x j) a * T (x j) b - T (x j) b * T (x j) a) i k = 0
        rw [(hcomm a b j).eq, sub_self]
        rfl
      simp only [hz, norm_zero]
      exact small_zero hρ
  obtain ⟨φ,hφ,y,hy,hg',hr,him⟩ := repair_rank_system hρ n G hg
    (fun i z => wordKernel (T z) (C z) (L z) (e i) (p i))
    (fun i => polynomial_wordKernel hT hC hL (e i) (p i)) x hx hs hnear S hS
  refine ⟨φ,hφ,y,hy,fun j t => hg' j (.inl t),?_,hr,him⟩
  intro j a b
  exact sub_eq_zero.mp (Matrix.ext fun i k => hg' j (.inr (a,b,i,k)))

end SimApprox
end
end

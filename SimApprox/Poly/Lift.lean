module

public import SimApprox.Poly.Minimal
public import SimApprox.Poly.OneRoot
public import SimApprox.Poly.PseudoDiv
public import SimApprox.Poly.ScaleEval

/-! # Lifting a fixed finite real polynomial system

Lemma 3.1, real coordinates. Only the successively chosen subsequences
depend on the sequence of approximate solutions. At each induction step
the system solved in the remaining variables is a fixed finite family.
-/

@[expose] public section
namespace SimApprox

open Polynomial Filter

universe u

private def Lifts (m : ℕ) : Prop :=
  ∀ {ι : Type u} [Finite ι] {ρ : ℕ → ℝ}, IsScale ρ →
    ∀ (F : ι → MvPolynomial (Fin m) ℝ) (x : ℕ → Fin m → ℝ),
    (∀ i, Moderate ρ (fun j => x j i)) →
    (∀ i, Small ρ (fun j => MvPolynomial.eval (x j) (F i))) →
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (y : ℕ → Fin m → ℝ),
      (∀ i, Small (ρ ∘ φ) (fun j => y j i - x (φ j) i)) ∧
      ∀ j i, MvPolynomial.eval (y j) (F i) = 0

variable {ι : Type u} [Finite ι] {m : ℕ} {ρ z : ℕ → ℝ} {x : ℕ → Fin m → ℝ}

/-- Apply the induction hypothesis to only the finitely many coefficients
through each polynomial's degree. -/
private theorem correct_coeffs (ih : Lifts.{u} m) (hρ : IsScale ρ)
    (hx : ∀ i, Moderate ρ (fun j => x j i)) (R : ι → Polynomial (MvPolynomial (Fin m) ℝ))
    (hc : ∀ i k, Small ρ (fun j => MvPolynomial.eval (x j) ((R i).coeff k))) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (y : ℕ → Fin m → ℝ),
      (∀ i, Small (ρ ∘ φ) (fun j => y j i - x (φ j) i)) ∧
      ∀ j i k, MvPolynomial.eval (y j) ((R i).coeff k) = 0 := by
  let G : (Σ i, Fin ((R i).natDegree + 1)) → MvPolynomial (Fin m) ℝ :=
    fun p => (R p.1).coeff p.2
  obtain ⟨φ, hφ, y, hy, he⟩ := ih hρ G x hx (fun p => hc p.1 p.2)
  refine ⟨φ, hφ, y, hy, fun j i k => ?_⟩
  rcases lt_or_ge k ((R i).natDegree + 1) with h | h
  · exact he j ⟨i, k, h⟩
  · rw [coeff_eq_zero_of_natDegree_lt h, _root_.map_zero]

/-- Move the last coordinate after correcting the coefficient variables.
The value remains small and both lower bounds survive the perturbation. -/
private theorem correct_last (hρ : IsScale ρ) (hx : ∀ i, Moderate ρ (fun j => x j i))
    (hz : Moderate ρ z) {y : ℕ → Fin m → ℝ}
    (hy : ∀ i, Small ρ (fun j => y j i - x j i)) (P : Polynomial (MvPolynomial (Fin m) ℝ))
    (hs : Small ρ (fun j => P.eval₂ (MvPolynomial.eval (x j)) (z j)))
    (ha : Apart ρ (fun j => MvPolynomial.eval (x j) P.leadingCoeff))
    (hd : Apart ρ (fun j => P.derivative.eval₂ (MvPolynomial.eval (x j)) (z j))) :
    ∃ w : ℕ → ℝ, Small ρ (fun j => w j - z j) ∧
      ∀ᶠ j in atTop, MvPolynomial.eval (y j) P.leadingCoeff ≠ 0 ∧
        P.eval₂ (MvPolynomial.eval (y j)) (w j) = 0 := by
  have hxy : ∀ i, Small ρ (fun j => x j i - y j i) := fun i => by
    simpa only [neg_sub] using (hy i).neg
  have hfg := small_mv_eval_sub hρ hx hxy
  have hdiff := small_eval₂_sub (f := fun j => MvPolynomial.eval (x j))
    (g := fun j => MvPolynomial.eval (y j)) (w := z)
    hρ (moderate_mv_eval hρ hx) hz hfg (by simpa only [sub_self] using small_zero hρ)
  have hs' : Small ρ (fun j => P.eval₂ (MvPolynomial.eval (y j)) (z j)) := by
    simpa only [sub_sub_cancel] using hs.sub (hdiff P) hρ
  have hy' : ∀ i, Moderate ρ (fun j => y j i) :=
    fun i => moderate_of_small_sub hρ (hx i) (hxy i)
  obtain ⟨w, hw, he⟩ := near_root P (f := fun j => MvPolynomial.eval (y j)) hρ
    (moderate_mv_eval hρ hy') hz hs' (hd.perturb (hdiff P.derivative) hρ)
  exact ⟨w, hw, ((ha.perturb (hfg P.leadingCoeff) hρ).eventually_ne hρ).and he⟩

private theorem lift_split (ih : Lifts.{u} m) (hρ : IsScale ρ)
    (hx : ∀ i, Moderate ρ (fun j => x j i)) (hz : Moderate ρ z)
    (F : ι → Polynomial (MvPolynomial (Fin m) ℝ))
    (hF : ∀ i, Small ρ (fun j => (F i).eval₂ (MvPolynomial.eval (x j)) (z j))) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (y : ℕ → Fin m → ℝ) (w : ℕ → ℝ),
      (∀ i, Small (ρ ∘ φ) (fun j => y j i - x (φ j) i)) ∧
      Small (ρ ∘ φ) (fun j => w j - z (φ j)) ∧
      ∀ᶠ j in atTop, ∀ i, (F i).eval₂ (MvPolynomial.eval (y j)) (w j) = 0 := by
  let f := fun j => MvPolynomial.eval (x j)
  rcases minimal_polynomial_dichotomy hρ hz f with hc | ⟨φ, hφ, P, hp, hs, ha, hd, hmin⟩
  · obtain ⟨φ, hφ, y, hy, he⟩ :=
      correct_coeffs ih hρ hx F (fun i => hc (F i) (hF i))
    refine ⟨φ, hφ, y, z ∘ φ, hy, by simpa using small_zero (hρ.subseq hφ), ?_⟩
    exact Eventually.of_forall fun j i =>
      eval₂_zero_of_coeff _ _ (.inr (Nat.lt_succ_self (F i).natDegree)) (fun k => he j i k)
  obtain ⟨b, Q, R, hdiv⟩ := pseudo_div_family hp F
  have hρ' := hρ.subseq hφ
  have hx' : ∀ i, Moderate (ρ ∘ φ) (fun j => x (φ j) i) := fun i => (hx i).subseq hφ
  have hf : ∀ a, Moderate (ρ ∘ φ) (fun j => f (φ j) a) :=
    moderate_mv_eval (x := x ∘ φ) hρ' hx'
  have hr : ∀ i k, Small (ρ ∘ φ) (fun j => f (φ j) ((R i).coeff k)) := by
    intro i
    apply hmin _ (hdiv i).2
    simp only [pseudo_div_eval (hdiv i).1]
    have hq := moderate_eval₂ (f := f ∘ φ) hρ' hf (hz.subseq hφ) (Q i)
    have ha' := (hf P.leadingCoeff).pow hρ' (b i)
    simpa only [Function.comp_apply, mul_comm] using
      (((hF i).subseq hφ).mul_moderate ha' hρ').sub (hs.mul_moderate hq hρ') hρ'
  obtain ⟨ψ, hψ, y, hy, he⟩ :=
    correct_coeffs (x := x ∘ φ) ih hρ' hx' R hr
  obtain ⟨w, hw, hroot⟩ := correct_last (x := x ∘ φ ∘ ψ)
    (hρ'.subseq hψ) (fun i => (hx' i).subseq hψ) ((hz.subseq hφ).subseq hψ) hy P
    (hs.subseq hψ) (ha.subseq hψ) (hd.subseq hψ)
  refine ⟨φ ∘ ψ, hφ.comp hψ, y, w, hy, hw, ?_⟩
  exact hroot.mono fun j hj i => pseudo_div_elim _ _ (hdiv i).1 (.inr (hdiv i).2)
    hj.1 hj.2 (fun k => he j i k)

private theorem lifts_all (m : ℕ) : Lifts.{u} m := by
  induction m with
  | zero =>
    intro ι _ ρ hρ F x _ hF
    refine ⟨id, strictMono_id, x, fun i => Fin.elim0 i, fun j i => ?_⟩
    have hc : ∀ k, MvPolynomial.eval (x k) (F i) = (F i).coeff 0 := by
      intro k
      conv => lhs; rw [MvPolynomial.eq_C_of_isEmpty (F i), MvPolynomial.eval_C]
    have hs : Small ρ (fun _ => (F i).coeff 0) := by simpa only [hc] using hF i
    exact (hc j).trans (tendsto_nhds_unique tendsto_const_nhds (hs.tendsto hρ))
  | succ m ih =>
    intro ι _ ρ hρ F x hx hF
    let u : ℕ → Fin m → ℝ := fun j => Fin.tail (x j)
    let z : ℕ → ℝ := fun j => x j 0
    let G := fun i => MvPolynomial.finSuccEquiv ℝ m (F i)
    have hG : ∀ i, Small ρ (fun j => (G i).eval₂ (MvPolynomial.eval (u j)) (z j)) := by
      intro i
      simpa only [G, ← eval_fin_cons, u, z, Fin.cons_self_tail] using hF i
    obtain ⟨φ, hφ, y, w, hy, hw, he⟩ :=
      lift_split (x := u) ih hρ (fun i => hx i.succ) (hx 0) G hG
    -- Drop a finite initial segment to get exact equations at every index.
    obtain ⟨k, hk⟩ := eventually_atTop.mp he
    let ψ := fun j : ℕ => j + k
    have hψ : StrictMono ψ := fun _ _ h => Nat.add_lt_add_right h k
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun j => Fin.cons (w (ψ j)) (y (ψ j)), ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hw.subseq hψ
      | succ i => exact (hy i).subseq hψ
    · intro j i
      rw [eval_fin_cons]
      exact hk (ψ j) (Nat.le_add_left k j) i

/-- A moderate approximate solution of a fixed finite system of real
polynomials admits exact solutions negligibly close on a single subsequence. -/
theorem lift_fixed_system (hρ : IsScale ρ) (F : ι → MvPolynomial (Fin m) ℝ)
    (x : ℕ → Fin m → ℝ) (hx : ∀ i, Moderate ρ (fun j => x j i))
    (hF : ∀ i, Small ρ (fun j => MvPolynomial.eval (x j) (F i))) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (y : ℕ → Fin m → ℝ),
      (∀ i, Small (ρ ∘ φ) (fun j => y j i - x (φ j) i)) ∧
      ∀ j i, MvPolynomial.eval (y j) (F i) = 0 :=
  lifts_all m hρ F x hx hF

/-- Use any fixed finite coordinate set, for instance a sum of matrix index sets. -/
theorem lift_finite_system {σ : Type*} [Finite σ] (hρ : IsScale ρ)
    (F : ι → MvPolynomial σ ℝ) (x : ℕ → σ → ℝ)
    (hx : ∀ i, Moderate ρ (fun j => x j i))
    (hF : ∀ i, Small ρ (fun j => MvPolynomial.eval (x j) (F i))) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (y : ℕ → σ → ℝ),
      (∀ i, Small (ρ ∘ φ) (fun j => y j i - x (φ j) i)) ∧
      ∀ j i, MvPolynomial.eval (y j) (F i) = 0 := by
  let := Fintype.ofFinite σ
  let e := Fintype.equivFin σ
  let G := fun i => MvPolynomial.rename e (F i)
  let u := fun j => x j ∘ e.symm
  have hG : ∀ i, Small ρ (fun j => MvPolynomial.eval (u j) (G i)) := fun i => by
    simpa [u, G, MvPolynomial.eval_rename, Function.comp_def] using hF i
  obtain ⟨φ, hφ, v, hv, he⟩ :=
    lift_fixed_system hρ G u (fun a => hx (e.symm a)) hG
  refine ⟨φ, hφ, fun j => v j ∘ e, fun i => ?_, fun j i => ?_⟩
  · simpa [u] using hv (e i)
  · rw [← MvPolynomial.eval_rename]
    exact he j i

end SimApprox
end

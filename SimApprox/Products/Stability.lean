module

public import SimApprox.Products.ArrayNorm
public import SimApprox.Algebra.SiteBounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Uniform perturbations of scalar data

All finite sums below have a fixed index type. The set of sites may
vary. Inverting a Euclidean length bounded below by one cannot amplify
the Euclidean perturbation.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products
open Filter

variable {ρ : ℕ → ℝ} {I : ℕ → Type} {u v z : (j : ℕ) → I j → ℝ}
  {x x' y y' : (j : ℕ) → I j → ℂ} {A : Type} [Fintype A]

theorem vecNorm_le_sum (w : A → ℂ) : vecNorm w ≤ ∑ a, ‖w a‖ :=
  Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩

theorem vecNorm_sub_le (w v : A → ℂ) : |vecNorm w - vecNorm v| ≤ vecNorm (w - v) := by
  let e (u : A → ℂ) : EuclideanSpace ℂ A := WithLp.toLp 2 u
  have he (u) : vecNorm u = ‖e u‖ := (EuclideanSpace.norm_eq _).symm
  rw [he,he,he]
  exact abs_norm_sub_norm_le (e w) (e v)

theorem moderate_add_le (hρ : IsScale ρ) (hu : UniformModerate ρ u) (hv : UniformModerate ρ v)
    (hz : ∀ j i, |z j i| ≤ u j i + v j i) : UniformModerate ρ z := by
  obtain ⟨a,ha,hu⟩ := hu
  obtain ⟨b,hb,hv⟩ := hv
  exact ⟨_,ha.add hb hρ,fun j i => (hz j i).trans
    (add_le_add ((le_abs_self _).trans (hu j i)) ((le_abs_self _).trans (hv j i)))⟩

variable [∀ j, Fintype (I j)]

theorem small_add_le (hρ : IsScale ρ) (hu : UniformSmall ρ u) (hv : UniformSmall ρ v)
    (hz : ∀ j i, |z j i| ≤ u j i + v j i) : UniformSmall ρ z := by
  have h := ((uniformSmall_iff_maxAbs hρ).mp hu).add ((uniformSmall_iff_maxAbs hρ).mp hv) hρ
  intro k
  filter_upwards [h k] with j hj i
  exact (hz j i).trans ((add_le_add ((le_abs_self _).trans (le_maxAbs u j i))
    ((le_abs_self _).trans (le_maxAbs v j i))).trans ((le_abs_self _).trans hj))

theorem small_mul (hρ : IsScale ρ) (hu : UniformSmall ρ u) (hv : UniformModerate ρ v) :
    UniformSmall ρ (fun j i => u j i * v j i) := by
  obtain ⟨b,hb,hv⟩ := hv
  have h := ((uniformSmall_iff_maxAbs hρ).mp hu).mul_moderate hb hρ
  intro k
  filter_upwards [h k] with j hj i
  rw [abs_mul]
  exact (mul_le_mul (le_maxAbs u j i) (hv j i) (abs_nonneg _) (maxAbs_nonneg _ _)).trans
    ((le_abs_self _).trans hj)

theorem small_sum_le (hρ : IsScale ρ) (f : (j : ℕ) → I j → A → ℝ)
    (hs : ∀ a, UniformSmall ρ (fun j i => f j i a))
    (hz : ∀ j i, |z j i| ≤ ∑ a, f j i a) : UniformSmall ρ z := by
  let b (j : ℕ) (a : A) := maxAbs (fun j i => f j i a) j
  have h := small_finite_sum (f := b) hρ (fun a => (uniformSmall_iff_maxAbs hρ).mp (hs a))
  intro k
  filter_upwards [h k] with j hj i
  refine (hz j i).trans ((Finset.sum_le_sum ?_).trans ((le_abs_self _).trans hj))
  exact fun a _ => (le_abs_self _).trans (le_maxAbs (fun j i => f j i a) j i)

/-- A pair of scalar entries of moderate size whose difference is negligible,
uniformly at all sites. -/
structure Stable (ρ : ℕ → ℝ) {I : ℕ → Type} (x x' : (j : ℕ) → I j → ℂ) : Prop where
  left : UniformModerate ρ (fun j i => ‖x j i‖)
  right : UniformModerate ρ (fun j i => ‖x' j i‖)
  diff : UniformSmall ρ (fun j i => ‖x j i - x' j i‖)

omit [∀ j, Fintype (I j)] in
theorem Stable.same (hρ : IsScale ρ) (hx : UniformModerate ρ (fun j i => ‖x j i‖)) :
    Stable ρ x x := by
  refine ⟨hx,hx,fun k => Eventually.of_forall fun j i => ?_⟩
  simpa using (pow_pos (hρ.pos j) k).le

omit [∀ j, Fintype (I j)] in
theorem Stable.fixed {x y : ℕ → ℂ}
    (hx : Moderate ρ (fun j => ‖x j‖)) (hy : Moderate ρ (fun j => ‖y j‖))
    (he : Small ρ (fun j => ‖x j - y j‖)) :
    Stable ρ (fun j (_ : I j) => x j) (fun j _ => y j) :=
  ⟨UniformModerate.const hx,UniformModerate.const hy,fun k => (he k).mono fun _ h _ => h⟩

omit [∀ j, Fintype (I j)] in
theorem Stable.const (hρ : IsScale ρ) (c : ℂ) :
    Stable ρ (fun j (_ : I j) => c) (fun _ _ => c) :=
  Stable.same hρ (UniformModerate.const (moderate_const hρ ‖c‖))

theorem Stable.mul (hx : Stable ρ x x') (hy : Stable ρ y y') (hρ : IsScale ρ) :
    Stable ρ (fun j i => x j i * y j i) (fun j i => x' j i * y' j i) := by
  refine ⟨by simpa only [norm_mul] using hx.left.mul hy.left hρ,
    by simpa only [norm_mul] using hx.right.mul hy.right hρ,?_⟩
  apply small_add_le hρ (small_mul hρ hx.diff hy.left) (small_mul hρ hy.diff hx.right)
  intro j i
  rw [abs_norm, ← norm_mul, ← norm_mul]
  convert norm_add_le ((x j i - x' j i) * y j i) ((y j i - y' j i) * x' j i) using 2
  ring

theorem Stable.sub (hx : Stable ρ x x') (hy : Stable ρ y y') (hρ : IsScale ρ) :
    Stable ρ (fun j i => x j i - y j i) (fun j i => x' j i - y' j i) := by
  refine ⟨moderate_add_le hρ hx.left hy.left ?_, moderate_add_le hρ hx.right hy.right ?_,
    small_add_le hρ hx.diff hy.diff ?_⟩
  · intro j i; rw [abs_norm]; exact norm_sub_le _ _
  · intro j i; rw [abs_norm]; exact norm_sub_le _ _
  · intro j i; rw [abs_norm,sub_sub_sub_comm]; exact norm_sub_le _ _

theorem Stable.sum (hρ : IsScale ρ) (f g : (j : ℕ) → I j → A → ℂ)
    (hs : ∀ a, Stable ρ (fun j i => f j i a) (fun j i => g j i a)) :
    Stable ρ (fun j i => ∑ a, f j i a) (fun j i => ∑ a, g j i a) := by
  refine ⟨UniformModerate.norm_sum hρ f (fun a => (hs a).left),
    UniformModerate.norm_sum hρ g (fun a => (hs a).right),?_⟩
  apply small_sum_le hρ (fun j i a => ‖f j i a - g j i a‖) (fun a => (hs a).diff)
  intro j i
  rw [abs_norm, ← Finset.sum_sub_distrib]
  exact norm_sum_le _ _

private theorem inv_length_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ‖(a : ℂ)⁻¹ - (b : ℂ)⁻¹‖ ≤ |a - b| := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le ha).ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hb).ne'
  rw [inv_sub_inv ha' hb',norm_div,norm_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_sub_comm,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
    (ha.trans (le_abs_self _)) (hb.trans (le_abs_self _)))

theorem Stable.inv_vecNorm (hρ : IsScale ρ) (f g : (j : ℕ) → I j → A → ℂ)
    (hs : ∀ a, Stable ρ (fun j i => f j i a) (fun j i => g j i a))
    (hf : ∀ j i, 1 ≤ vecNorm (f j i)) (hg : ∀ j i, 1 ≤ vecNorm (g j i)) :
    Stable ρ (fun j i => (vecNorm (f j i) : ℂ)⁻¹) (fun j i => (vecNorm (g j i) : ℂ)⁻¹) := by
  have hm (u : (j : ℕ) → I j → A → ℂ) (hu : ∀ j i, 1 ≤ vecNorm (u j i)) :
      UniformModerate ρ (fun j i => ‖(vecNorm (u j i) : ℂ)⁻¹‖) := by
    refine ⟨_,moderate_const hρ 1,?_⟩
    intro j i
    rw [abs_norm,norm_inv,Complex.norm_real,Real.norm_eq_abs]
    exact inv_le_one_of_one_le₀ ((hu j i).trans (le_abs_self _))
  refine ⟨hm f hf, hm g hg, ?_⟩
  apply small_sum_le hρ (fun j i a => ‖f j i a - g j i a‖) (fun a => (hs a).diff)
  intro j i
  rw [abs_norm]
  exact (inv_length_le (hf j i) (hg j i)).trans
    ((vecNorm_sub_le _ _).trans (vecNorm_le_sum _))

end SimApprox.Products
end
end

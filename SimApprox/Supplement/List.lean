module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fixed lists of marked cuts (Supplement, Lemma S1.2)

A list is indexed by positions, so a repeated marked side contributes once
for each occurrence. We sum over a finite product of Bernoulli trials and
bound both exponential moments of every nonempty subset of size at most n+1.
Taking the ratio of two counts then gives the conditional bound in (F).
-/

@[expose] public section
noncomputable section

namespace SimApprox
open Finset Real
variable {d m n : ℕ}

/-- Number of list positions whose marked side contains S. -/
def testCount (C : Fin m → Finset (Fin d)) (S : Finset (Fin d)) : ℕ :=
  (univ.filter fun j => S ⊆ C j).card

/-- Condition (F), clearing the positive denominator of the conditional frequency. -/
def testCondition (n : ℕ) (θ : ℝ) (C : Fin m → Finset (Fin d)) : Prop :=
  ∀ S : Finset (Fin d), 1 ≤ S.card → S.card ≤ n →
    0 < testCount C S ∧ ∀ i ∉ S, (testCount C (insert i S) : ℝ) ≤ θ * testCount C S

/-- Parameter in (F). -/
def testTheta (n : ℕ) : ℝ :=
  (log ((n : ℝ) + 1) - log n) / (2 * log ((n : ℝ) + 1))

/-- The explicit ceiling in Lemma S1.2. -/
def testLength (n d : ℕ) : ℕ :=
  ⌈32 * ((n : ℝ) + 2) * ((testTheta n / 4) ^ (n + 1))⁻¹ * log (2 * d)⌉₊

theorem testTheta_bounds (hn : 1 ≤ n) : 0 < testTheta n ∧ testTheta n ≤ 1/2 := by
  have h : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hl := log_pos (show 1 < (n : ℝ) + 1 by linarith)
  have hg := log_lt_log (by linarith : 0 < (n : ℝ)) (lt_add_one (n : ℝ))
  have hp : 0 < 2 * log ((n : ℝ) + 1) := by positivity
  unfold testTheta
  exact ⟨div_pos (sub_pos.mpr hg) hp,(div_le_iff₀ hp).mpr (by linarith [log_natCast_nonneg n])⟩

private def marked (x : Fin d → Bool) : Finset (Fin d) := univ.filter fun i => x i

private def coin (p : ℝ) (x : Bool) : ℝ := if x then p else 1 - p

private def weight (p : ℝ) (x : Fin d → Bool) : ℝ := ∏ i, coin p (x i)

private theorem weight_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (x : Fin d → Bool) :
    0 < weight p x := by
  apply prod_pos
  intro i _
  unfold coin
  split
  · exact hp
  exact sub_pos.mpr hp1

private theorem weight_sum (p : ℝ) : ∑ x : Fin d → Bool, weight p x = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : Fin d) b => coin p b)]
  simp [coin]

private theorem cover_sum (p : ℝ) (S : Finset (Fin d)) :
    ∑ x : Fin d → Bool, weight p x * (if S ⊆ marked x then 1 else 0) =
      p ^ S.card := by
  let f := fun (i : Fin d) (b : Bool) => if i ∈ S → b = true then coin p b else 0
  have row (x : Fin d → Bool) :
      weight p x * (if S ⊆ marked x then 1 else 0) = ∏ i, f i (x i) := by
    have hx : S ⊆ marked x ↔ ∀ i, i ∈ S → x i = true := by
      simp [Finset.subset_iff, marked]
    simp [f, Fintype.prod_ite_zero, weight, hx]
  have col (i : Fin d) : ∑ b, f i b = if i ∈ S then p else 1 := by
    by_cases hi : i ∈ S <;> simp [f, coin, hi]
  simp_rw [row]
  rw [← Fintype.prod_sum f]
  simp_rw [col]
  rw [prod_ite_mem univ S (fun _ => p), univ_inter, prod_const]

private def mass (p : ℝ) (w : Fin m → Fin d → Bool) : ℝ := ∏ j, weight p (w j)

private theorem mass_sum (p : ℝ) : ∑ w : Fin m → Fin d → Bool, mass p w = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : Fin m) (x : Fin d → Bool) => weight p x)]
  simp [weight_sum]

private theorem mgf {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (S : Finset (Fin d)) (t : ℝ) (m : ℕ) :
    ∑ w : Fin m → Fin d → Bool, mass p w * exp (t * testCount (marked ∘ w) S) ≤
      exp (((m : ℝ) * p ^ S.card) * (exp t - 1)) := by
  let f := fun (x : Fin d → Bool) => weight p x * exp (t * (if S ⊆ marked x then 1 else 0))
  have hsum : ∑ x, f x = p ^ S.card * (exp t - 1) + 1 := by
    rw [← cover_sum p S, sum_mul, ← weight_sum (d := d) p, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    simp only [f]
    split <;> simp [weight_sum]
    ring
  have hrow (w : Fin m → Fin d → Bool) :
      mass p w * exp (t * testCount (marked ∘ w) S) = ∏ j, f (w j) := by
    simp only [f, mass, prod_mul_distrib, ← exp_sum, ← Finset.mul_sum, sum_boole,
      testCount, Function.comp_apply]
  simp_rw [hrow]
  rw [← Fintype.prod_sum (fun (_ : Fin m) x => f x)]
  simp only [hsum, prod_const, card_univ, Fintype.card_fin]
  rw [mul_assoc, exp_natCast_mul]
  apply pow_le_pow_left₀ _ (add_one_le_exp _) _
  rw [← hsum]
  exact sum_nonneg fun x _ => mul_nonneg (weight_pos hp hp1 x).le (exp_pos _).le


/-- Two elementary estimates suffice for using log 2 in both moments. -/
private theorem log_two_bounds : 7/12 ≤ log 2 ∧ log 2 ≤ 5/6 := by
  have hab : log 2 = log (4/3) + log (3/2) := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have ha := log_le_sub_one_of_pos (show 0 < ((4/3:ℝ)⁻¹) by norm_num)
  have hb := log_le_sub_one_of_pos (show 0 < ((3/2:ℝ)⁻¹) by norm_num)
  rw [log_inv] at ha hb
  constructor
  · linarith
  · linarith [log_le_sub_one_of_pos (show 0 < (4/3:ℝ) by norm_num),
      log_le_sub_one_of_pos (show 0 < (3/2:ℝ) by norm_num)]

private def penalty (μ x : ℝ) : ℝ :=
  exp (log 2 * (μ/2 - x)) + exp (log 2 * (x - 2 * μ))

private theorem penalty_small {μ x : ℝ} (h : penalty μ x < 1) :
    μ/2 < x ∧ x < 2 * μ := by
  have hl := log_pos (show (1:ℝ) < 2 by norm_num)
  unfold penalty at h
  have h₁ := (lt_add_of_pos_right _ (exp_pos _)).trans h
  have h₂ := (lt_add_of_pos_left _ (exp_pos _)).trans h
  rw [exp_lt_one_iff] at h₁ h₂
  exact ⟨sub_neg.mp (neg_of_mul_neg_right h₁ hl.le), sub_neg.mp (neg_of_mul_neg_right h₂ hl.le)⟩

private theorem penalty_bound {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (S : Finset (Fin d)) (m : ℕ) :
    ∑ w : Fin m → Fin d → Bool,
      mass p w * penalty (m * p ^ S.card) (testCount (marked ∘ w) S) ≤
      2 * exp (-((m : ℝ) * p ^ S.card) / 16) := by
  let μ := (m : ℝ) * p ^ S.card
  have hμ : 0 ≤ μ := by unfold μ; positivity
  have shift (a b : ℝ) :
      (∑ w : Fin m → Fin d → Bool,
        mass p w * exp (a * testCount (marked ∘ w) S + b)) ≤
        exp (μ * (exp a - 1) + b) := by
    simp only [exp_add, ← mul_assoc, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (mgf hp hp1 S a m) (exp_pos _).le
  have e₁ (x : ℝ) : log 2 * (μ / 2 - x) = (-log 2) * x + log 2 * (μ / 2) := by ring
  have e₂ (x : ℝ) : log 2 * (x - 2 * μ) = log 2 * x + -(log 2 * (2 * μ)) := by ring
  change (∑ w : Fin m → Fin d → Bool, mass p w * penalty μ _) ≤ 2 * exp (-μ / 16)
  rw [two_mul (exp (-μ / 16))]
  simp only [penalty, e₁, e₂, mul_add, sum_add_distrib]
  apply add_le_add
  · refine (shift (-log 2) (log 2 * (μ / 2))).trans (exp_le_exp.mpr ?_)
    rw [exp_neg, exp_log (by norm_num : (0:ℝ) < 2)]
    linarith only [hμ, mul_le_mul_of_nonneg_right log_two_bounds.2 hμ]
  · refine (shift (log 2) (-(log 2 * (2 * μ)))).trans (exp_le_exp.mpr ?_)
    rw [exp_log (by norm_num : (0:ℝ) < 2)]
    linarith only [hμ, mul_le_mul_of_nonneg_right log_two_bounds.1 hμ]


/-- Words of length r suffice to index all nonempty sets of at most r axes. -/
private def wordSet {r : ℕ} (a : Fin r → Fin d) : Finset (Fin d) :=
  univ.image a

private theorem wordSet_surj {r : ℕ} (S : Finset (Fin d))
    (hs : 1 ≤ S.card) (h : S.card ≤ r) :
    ∃ a : Fin r → Fin d, wordSet a = S := by
  have ho : Nonempty ↥S := (card_pos.mp hs).to_subtype
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin r) by simpa using h)
  obtain ⟨b,hb⟩ := e.injective.hasLeftInverse
  refine ⟨fun j => (b j).val,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (b j).property
  intro hi
  exact mem_image.mpr ⟨e ⟨i,hi⟩,mem_univ _,congrArg Subtype.val (hb ⟨i,hi⟩)⟩

private theorem union_cost {p : ℝ} (hp : 0 < p) (hd : 2 ≤ d)
    (hm : 32 * ((n : ℝ) + 2) * (p ^ (n + 1))⁻¹ * log (2 * d) ≤ (m : ℝ)) :
    (d : ℝ) ^ (n + 1) * (2 * exp (-((m : ℝ) * p ^ (n + 1)) / 16)) < 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := by linarith
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hdp : 0 < log (2 * d) := log_pos (by linarith)
  have l₁ : log 2 ≤ log (2 * (d : ℝ)) := log_le_log h₂ (by linarith)
  have l₂ : log d ≤ log (2 * (d : ℝ)) := log_le_log hd₀ (by linarith)
  have hbound : 32 * ((n : ℝ) + 2) * log (2 * d) ≤ (m : ℝ) * p ^ (n + 1) := by
    have h := mul_le_mul_of_nonneg_right hm (pow_pos hp (n+1)).le
    rwa [mul_right_comm _ (log (2 * d)), mul_assoc _ _ (p ^ (n+1)),
      inv_mul_cancel₀ (pow_pos hp (n+1)).ne', mul_one] at h
  rw [← exp_log (pow_pos hd₀ (n+1)), log_pow, ← exp_log h₂, ← exp_add, ← exp_add,
    exp_lt_one_iff]
  push_cast
  linarith only [hbound, hdp, mul_pos (show 0 < (n:ℝ) + 1 by positivity) hdp,
    l₁, mul_le_mul_of_nonneg_left l₂ (show 0 ≤ (n:ℝ) + 1 by positivity)]

private theorem counts_simultaneous {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hd : 2 ≤ d)
    (hm : 32 * ((n : ℝ) + 2) * (p ^ (n + 1))⁻¹ * log (2 * d) ≤ (m : ℝ)) :
    ∃ C : Fin m → Finset (Fin d), ∀ S : Finset (Fin d), 1 ≤ S.card → S.card ≤ n+1 →
      m * p ^ S.card / 2 < testCount C S ∧ (testCount C S : ℝ) < 2 * (m * p ^ S.card) := by
  let V := Fin (n + 1) → Fin d
  let W := Fin m → Fin d → Bool
  let f := fun (w : W) (a : V) =>
    penalty (m * p ^ (wordSet a).card) (testCount (marked ∘ w) (wordSet a))
  have hpos (w : W) (a : V) : 0 ≤ f w a :=
    add_nonneg (exp_pos _).le (exp_pos _).le
  let c := 2 * exp (-((m : ℝ) * p ^ (n + 1)) / 16)
  have hu (a : V) : ∑ w : W, mass p w * f w a ≤ c := by
    refine (penalty_bound hp hp1 (wordSet a) m).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply neg_le_neg
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply pow_le_pow_of_le_one hp.le hp1.le
    exact card_image_le.trans_eq (by simp)
  have ht : ∑ w : W, mass p w * (∑ a : V, f w a) < ∑ w : W, mass p w := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, mass_sum]
    apply (sum_le_sum (s := univ) (fun a _ => hu a)).trans_lt
    simpa [V, Fintype.card_fun, c] using union_cost hp hd hm
  obtain ⟨w,_,hw⟩ := exists_lt_of_sum_lt ht
  have hmass : 0 < mass p w := prod_pos fun _ _ => weight_pos hp hp1 _
  have h₁ : ∑ a : V, f w a < 1 :=
    (mul_lt_mul_iff_right₀ hmass).mp (by rwa [mul_one])
  refine ⟨marked ∘ w,?_⟩
  intro S hs h
  obtain ⟨a,rfl⟩ := wordSet_surj S hs h
  apply penalty_small
  exact lt_of_le_of_lt (single_le_sum (f := f w) (fun j _ => hpos w j) (mem_univ a)) h₁


/-- Lemma S1.2. Requiring simultaneous control for S and S ∪ {i}
avoids conditioning on the random list of positions containing S. -/
theorem test_list (n d : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) :
    ∃ C : Fin (testLength n d) → Finset (Fin d), testCondition n (testTheta n) C := by
  obtain ⟨hθ,hθ'⟩ := testTheta_bounds hn
  let p := testTheta n / 4
  have hp : 0 < p := by unfold p; positivity
  have hp1 : p < 1 := by unfold p; linarith
  let m := testLength n d
  obtain ⟨C,hC⟩ := counts_simultaneous hp hp1 hd
    (n := n) (m := m) (Nat.le_ceil _)
  refine ⟨C,?_⟩
  intro S hs h
  have hmin := (hC S hs (Nat.le_succ_of_le h)).1
  constructor
  · have hc : (0:ℝ) < testCount C S := lt_of_le_of_lt (by positivity) hmin
    exact_mod_cast hc
  intro i hi
  have hcard := card_insert_of_notMem hi
  have hmax := (hC (insert i S) (by omega) (by omega)).2
  rw [hcard,pow_succ] at hmax
  calc
    (testCount C (insert i S) : ℝ) ≤ 2 * (m * (p ^ S.card * p)) := hmax.le
    _ = testTheta n * (m * p ^ S.card / 2) := by unfold p; ring
    _ ≤ testTheta n * testCount C S := mul_le_mul_of_nonneg_left hmin.le hθ.le

/-- The ceiling still gives a logarithmic list uniformly in d. -/
theorem testLength_log (n : ℕ) (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 < A ∧ ∀ d : ℕ, 2 ≤ d → (testLength n d : ℝ) ≤ A * log (2 * d) := by
  let B := 32 * ((n : ℝ) + 2) * ((testTheta n / 4) ^ (n + 1))⁻¹
  have ht := (testTheta_bounds hn).1
  have hb : 0 < B := by unfold B; positivity
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨B + 1 / log 2,by positivity,?_⟩
  intro d hd
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hl := log_le_log (show (0:ℝ) < 2 by norm_num) (show 2 ≤ 2 * (d:ℝ) by linarith)
  have h₁ : 1 ≤ 1 / log 2 * log (2 * (d:ℝ)) := by
    rw [one_div,inv_mul_eq_div]
    exact (one_le_div h₂).mpr hl
  rw [add_mul]
  exact (Nat.ceil_lt_add_one (mul_nonneg hb.le (h₂.le.trans hl))).le.trans
    (add_le_add le_rfl h₁)

end SimApprox
end
end

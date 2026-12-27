module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import SimApprox.Supplement.List
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Entropy estimates in Lemma S3.1

The averaging result takes submodularity as an explicit hypothesis.
The scalar estimates apply directly to finite probability distributions,
including distributions with zero entries. We also derive the small-side
estimate from spectral hypotheses and bound its coefficient uniformly in d.
-/

@[expose] public section
noncomputable section

namespace SimApprox
open Finset Real

/-- The first assertion of Lemma S3.1 for arbitrary nonnegative weights.
Choose an element with smallest marginal weight. Delete it and use its
marginal as the threshold in the induction.
No monotonicity of h is required. -/
theorem entropy_cover {α Ω : Type} [DecidableEq α] [Fintype Ω]
    (h : Finset α → ℝ) (h₀ : h ∅ = 0) (hpos : ∀ S, 0 ≤ h S)
    (hsub : ∀ S T, h (S ∪ T) + h (S ∩ T) ≤ h S + h T)
    (w : Ω → ℝ) (hw : ∀ j, 0 ≤ w j) (J : Finset α)
    (D : Ω → Finset α) (hD : ∀ j, D j ⊆ J) (t : ℝ)
    (ht : ∀ i ∈ J, t ≤ ∑ j, if i ∈ D j then w j else 0) :
    t * h J ≤ ∑ j, w j * h (D j) := by
  induction J using Finset.strongInductionOn generalizing D t with
  | _ J ih =>
    by_cases hJ : J.Nonempty
    · let p := fun i => ∑ j, if i ∈ D j then w j else 0
      obtain ⟨i,hi,hmin⟩ := exists_min_image J p hJ
      let T := J.erase i
      let E := fun j => (D j).erase i
      have hm (a) (ha : a ∈ T) : p i ≤ ∑ j, if a ∈ E j then w j else 0 := by
        have he := mem_erase.mp ha
        have hne : a ≠ i := he.1
        simpa [E,hne,p] using hmin a he.2
      have hrec := ih T (erase_ssubset hi) E (fun j => erase_subset_erase i (hD j)) (p i) hm
      let δ := h J - h T
      have step (j : Ω) :
          w j * h (E j) + (if i ∈ D j then w j else 0) * δ ≤ w j * h (D j) := by
        by_cases hij : i ∈ D j
        · have hu : D j ∪ T = J := by
            refine Subset.antisymm (union_subset (hD j) (erase_subset i J)) ?_
            intro a ha
            by_cases he : a = i
            · exact mem_union_left _ (he.symm ▸ hij)
            exact mem_union_right _ (mem_erase.mpr ⟨he,ha⟩)
          have hv : D j ∩ T = E j := by
            ext a
            simp only [T,E,mem_inter,mem_erase]
            exact ⟨fun x => ⟨x.2.1,x.1⟩, fun x => ⟨x.2,x.1,hD j x.2⟩⟩
          have hs := hsub (D j) T
          rw [hu,hv] at hs
          rw [ite_eq_left hij, ← mul_add]
          apply mul_le_mul_of_nonneg_left _ (hw j)
          unfold δ
          linarith
        simp [hij,E]
      have hb := sum_le_sum (s := univ) (fun j _ => step j)
      rw [sum_add_distrib, ← Finset.sum_mul] at hb
      refine (mul_le_mul_of_nonneg_right (ht i hi) (hpos J)).trans ?_
      change p i * h J ≤ _
      calc
        p i * h J = p i * h T + p i * δ := by unfold δ; ring
        _ ≤ _ := (add_le_add_left hrec _).trans hb
    have hJ' : J = ∅ := by simpa using hJ
    rw [hJ',h₀,mul_zero]
    exact sum_nonneg fun j _ => mul_nonneg (hw j) (hpos _)

/-- Entropy of a distribution in nats. In Lean the zero terms vanish. -/
def finiteEntropy {ι : Type} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i, -(p i * log (p i))

variable {ι : Type} [Fintype ι] {p : ι → ℝ}

theorem finiteEntropy_nonneg (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    0 ≤ finiteEntropy p := by
  refine sum_nonneg fun i _ => neg_nonneg.mpr ?_
  exact mul_nonpos_of_nonneg_of_nonpos (hp i) (log_nonpos (hp i)
    ((single_le_sum (fun j _ => hp j) (mem_univ i)).trans_eq hs))

/-- A bound on the largest probability gives a lower bound for entropy. -/
theorem finiteEntropy_lower (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {r : ℝ} (hmax : ∀ i, p i ≤ r⁻¹) : log r ≤ finiteEntropy p := by
  calc
    log r = ∑ i, p i * log r := by rw [← Finset.sum_mul,hs,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rcases (hp i).eq_or_lt with h | h
      · simp [← h]
      have h₁ := log_le_log h (hmax i)
      rw [log_inv] at h₁
      linarith only [mul_le_mul_of_nonneg_left h₁ h.le]


omit [Fintype ι] in
/-- Maximum contribution from a block of total mass t and cardinality at most k. -/
private theorem entropy_piece {s : Finset ι} (hp : ∀ i, 0 ≤ p i)
    {k : ℝ} (hk : 0 < k) (hc : (s.card : ℝ) ≤ k)
    {t : ℝ} (ht : ∑ i ∈ s, p i = t) :
    ∑ i ∈ s, -(p i * log (p i)) ≤ t * log k - t * log t := by
  have ht₀ : 0 ≤ t := (sum_nonneg fun i _ => hp i).trans_eq ht
  have hbound (i) (hi : i ∈ s) :
      -(p i * log (p i)) ≤ p i * log k - p i * log t + t / k - p i := by
    rcases (hp i).eq_or_lt with h | h
    · simpa [← h] using div_nonneg ht₀ hk.le
    have ht₁ : 0 < t := h.trans_le ((single_le_sum (f := p) (fun j _ => hp j) hi).trans_eq ht)
    have c := log_le_sub_one_of_pos (div_pos ht₁ (mul_pos hk h))
    rw [log_div ht₁.ne' (mul_pos hk h).ne',log_mul hk.ne' h.ne'] at c
    have a := mul_le_mul_of_nonneg_left c h.le
    rw [mul_sub (p i) (_ / _), show p i * (t / (k * p i)) = t / k by field_simp] at a
    linarith only [a]
  have hc' : (s.card : ℝ) * (t / k) ≤ t := by
    calc
      _ ≤ k * (t / k) := mul_le_mul_of_nonneg_right hc (div_nonneg ht₀ hk.le)
      _ = _ := by field_simp
  have h := sum_le_sum (s := s) hbound
  simp only [sum_sub_distrib,sum_add_distrib,← Finset.sum_mul,ht,sum_const,nsmul_eq_mul] at h
  linarith only [h,hc']

private theorem entropy_term {x : ℝ} (hx : 0 ≤ x) :
    -(x * log x) ≤ 1 - x := by
  rcases hx.eq_or_lt with e | h
  · simp [← e]
  have h₁ := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at h₁
  have a := mul_le_mul_of_nonneg_left h₁ h.le
  rw [mul_sub x (x⁻¹),mul_inv_cancel₀ h.ne'] at a
  linarith only [a]

theorem binaryEntropy_sq_le {z : ℝ} (hz : 0 ≤ z) (hz₁ : z^2 ≤ 1) :
    -((1-z^2) * log (1-z^2)) - z^2 * log (z^2) ≤ 3 * z := by
  rw [log_pow]
  push_cast
  have hle : z^2 ≤ z := by nlinarith
  linarith only [entropy_term (sub_nonneg.mpr hz₁),hle,
    mul_le_mul_of_nonneg_left (entropy_term hz) hz,sq_nonneg z]


/-- The second assertion of Lemma S3.1. The distinguished set s has at most n
indices, and the remaining squared singular values have total mass z². -/
theorem finiteEntropy_upper [DecidableEq ι] {n R d : ℕ} {z : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (s : Finset ι) (hn : 1 ≤ n) (hcard : s.card ≤ n)
    (hR : 1 ≤ R) (hr : sᶜ.card ≤ R^d) (hz : 0 ≤ z)
    (htail : ∑ i ∈ sᶜ, p i = z^2) :
    finiteEntropy p ≤ log n + (3 + (d : ℝ) * log R) * z := by
  have hhead : ∑ i ∈ s, p i = 1 - z^2 := by
    rw [eq_sub_iff_add_eq,← htail,sum_add_sum_compl,hs]
  have hz₁ := sub_nonneg.mp ((sum_nonneg (fun i _ => hp i)).trans_eq hhead)
  have hnc : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hRc : (0 : ℝ) < R := by exact_mod_cast (show 0 < R from hR)
  have hc : (s.card : ℝ) ≤ n := by exact_mod_cast hcard
  have hrc : (sᶜ.card : ℝ) ≤ (R : ℝ)^d := by exact_mod_cast hr
  have h₀ := entropy_piece hp hnc hc hhead
  have h₁ := entropy_piece hp (pow_pos hRc d) hrc htail
  rw [log_pow] at h₁
  have h₂ := binaryEntropy_sq_le hz hz₁
  have hle : z^2 ≤ z := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_right hle
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (log_natCast_nonneg R))
  have h₄ := mul_nonneg (sq_nonneg z) (log_natCast_nonneg n)
  rw [finiteEntropy,← sum_add_sum_compl s]
  linarith only [h₀,h₁,h₂,h₃,h₄]

variable {d m n : ℕ} {C : Fin m → Finset (Fin d)}

/-- Conditional averaging over marked sides containing S, retaining repetitions. -/
theorem testCondition.entropy_cover {θ : ℝ} (hC : testCondition n θ C)
    {S : Finset (Fin d)} (hs : 1 ≤ S.card) (hn : S.card ≤ n)
    (h : Finset (Fin d) → ℝ) (h₀ : h ∅ = 0) (hpos : ∀ T, 0 ≤ h T)
    (hsub : ∀ A B, h (A ∪ B) + h (A ∩ B) ≤ h A + h B)
    {u : ℝ} (hu : ∀ j, S ⊆ C j → h (C j)ᶜ ≤ u) :
    (1 - θ) * h Sᶜ ≤ u := by
  let D := fun j => if S ⊆ C j then (C j)ᶜ else ∅
  have hD (j) : D j ⊆ Sᶜ := by
    dsimp [D]
    split
    · exact compl_le_compl ‹S ⊆ C j›
    exact empty_subset _
  obtain ⟨hc,hθ⟩ := hC S hs hn
  have hcp : 0 < (testCount C S : ℝ) := by exact_mod_cast hc
  have cnt (T : Finset (Fin d)) :
      ∑ j, (if T ⊆ C j then (1 : ℝ) else 0) = testCount C T := by
    rw [sum_boole,testCount]
  have ht (i) (hi : i ∈ Sᶜ) :
      (1 - θ) * (testCount C S : ℝ) ≤ ∑ j, (if i ∈ D j then (1 : ℝ) else 0) := by
    have ha : (∑ j, if i ∈ D j then (1 : ℝ) else 0) + testCount C (insert i S) =
        (testCount C S : ℝ) := by
      rw [← cnt,← cnt S,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : S ⊆ C j <;> by_cases hj' : i ∈ C j <;>
        simp [D,hj,hj',insert_subset_iff]
    linarith only [ha,hθ i (mem_compl.mp hi)]
  have hb := SimApprox.entropy_cover h h₀ hpos hsub (fun _ => 1) (fun _ => zero_le_one)
    Sᶜ D hD _ ht
  have hm : ∑ j, 1 * h (D j) ≤ ∑ j, (if S ⊆ C j then (1 : ℝ) else 0) * u := by
    refine sum_le_sum fun j _ => ?_
    by_cases hj : S ⊆ C j
    · simpa [D,hj] using hu j hj
    simp [D,hj,h₀]
  rw [← Finset.sum_mul,cnt] at hm
  apply (mul_le_mul_iff_right₀ hcp).mp
  linarith only [hb,hm]

/-- Positive gap in the entropy test. -/
def testGamma (n : ℕ) : ℝ :=
  (1 - testTheta n) * log ((n : ℝ) + 1) - log n

theorem testGamma_pos (hn : 1 ≤ n) : 0 < testGamma n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := log_pos (show 1 < (n : ℝ) + 1 by linarith)
  have hg := log_lt_log (by linarith : 0 < (n : ℝ)) (lt_add_one (n : ℝ))
  have he : testGamma n = (log ((n : ℝ) + 1) - log n) / 2 := by
    unfold testGamma testTheta
    field_simp
    ring
  rw [he]
  linarith

theorem finiteEntropy_of_atom (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {a : ι} (ha : p a = 1) : finiteEntropy p = 0 := by
  classical
  have h := hs
  rw [← add_sum_erase univ p (mem_univ a),ha] at h
  have hz : ∑ i ∈ univ.erase a, p i = 0 := by linarith
  unfold finiteEntropy
  apply sum_eq_zero
  intro i _
  by_cases hia : i = a
  · simp [hia,ha]
  have hi := single_le_sum (f := p) (fun j _ => hp j) (mem_erase.mpr ⟨hia,mem_univ i⟩)
  have hi' := le_antisymm (hi.trans_eq hz) (hp i)
  simp [hi']

/-- Entropy step in Theorem S1.1. The family p models the distributions of
squared singular values of the normalized capped tensor, padded with zeros.
The hypotheses specify strong subadditivity, mass and cut bounds separately.
Here Z is the positive norm of the capped tensor. -/
theorem testCondition.entropy_test [DecidableEq ι] {R : ℕ}
    (hn : 1 ≤ n) (hC : testCondition n (testTheta n) C)
    {S : Finset (Fin d)} (hs : 1 ≤ S.card) (hsn : S.card ≤ n)
    (hR : 1 ≤ R) (hsize : Fintype.card ι ≤ R^d)
    (p : Finset (Fin d) → ι → ℝ) (hp : ∀ B i, 0 ≤ p B i)
    (hmass : ∀ B, ∑ i, p B i = 1) (hatom : ∃ a, p ∅ a = 1)
    (hsub : ∀ A B, finiteEntropy (p (A ∪ B)) + finiteEntropy (p (A ∩ B)) ≤
      finiteEntropy (p A) + finiteEntropy (p B))
    (hmax : ∀ i, p Sᶜ i ≤ ((n : ℝ) + 1)⁻¹)
    {ε Z : ℝ} (hε : 0 ≤ ε) (hZ : 0 < Z)
    (htail : ∀ j, S ⊆ C j → ∃ s : Finset ι, s.card ≤ n ∧
      ∑ i ∈ sᶜ, p (C j)ᶜ i ≤ (ε / Z)^2) :
    Z ≤ (3 + (d : ℝ) * log R) / testGamma n * ε := by
  let K := 3 + (d : ℝ) * log R
  have hK : 0 ≤ K :=
    add_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg d) (log_natCast_nonneg R))
  have hu (j) (hj : S ⊆ C j) :
      finiteEntropy (p (C j)ᶜ) ≤ log n + K * (ε / Z) := by
    obtain ⟨s,hcard,ht⟩ := htail j hj
    let q := p (C j)ᶜ
    let z := √(∑ i ∈ sᶜ, q i)
    have hz : 0 ≤ z := sqrt_nonneg _
    have hz' : ∑ i ∈ sᶜ, q i = z^2 := (sq_sqrt (sum_nonneg fun i _ => hp _ i)).symm
    have hle : z ≤ ε / Z := sqrt_le_iff.mpr ⟨div_nonneg hε hZ.le,ht⟩
    have hr := (card_le_univ sᶜ).trans hsize
    apply (finiteEntropy_upper (hp _) (hmass _) s hn hcard hR hr hz hz').trans
    exact add_le_add_right (mul_le_mul_of_nonneg_left hle hK) _
  obtain ⟨a,ha⟩ := hatom
  have h₀ := finiteEntropy_of_atom (hp ∅) (hmass ∅) ha
  have hpos := fun B => finiteEntropy_nonneg (hp B) (hmass B)
  have hb := hC.entropy_cover hs hsn (fun B => finiteEntropy (p B)) h₀ hpos hsub hu
  have hlo := finiteEntropy_lower (hp _) (hmass _) hmax
  have hθ : 0 ≤ 1 - testTheta n := by linarith [(testTheta_bounds hn).2]
  have hgap : testGamma n ≤ K * (ε / Z) := by
    unfold testGamma
    linarith only [hb,mul_le_mul_of_nonneg_left hlo hθ]
  rw [← mul_div_assoc] at hgap
  rw [div_mul_eq_mul_div,le_div_iff₀ (testGamma_pos hn),mul_comm Z]
  exact (le_div_iff₀ hZ).mp hgap

/-- Bound for each compressed local dimension in the canonical length list. -/
def testDimension (n d : ℕ) := (4*n^2)^(testLength n d)

/-- The full coefficient in the small-side estimate of Theorem S1.1. -/
def testCoefficient (n d : ℕ) : ℝ :=
  2^(testLength n d + 1) * √(d : ℝ) +
    (3 + (d : ℝ) * log (testDimension n d)) / testGamma n

theorem testDimension_ge (d : ℕ) (hn : 1 ≤ n) :
    2^(testLength n d) ≤ testDimension n d := by
  have h₂ : 1 ≤ n^2 := one_le_pow₀ hn
  exact Nat.pow_le_pow_left (show 2 ≤ 4*n^2 by omega) _

theorem testDimension_poly (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, ∀ d : ℕ, 2 ≤ d → (testDimension n d : ℝ) ≤ (d : ℝ)^k := by
  obtain ⟨A,_,ha⟩ := testLength_log n hn
  let q := 4*n^2
  have hq : 1 ≤ q := by unfold q; have := one_le_pow₀ (n := 2) hn; omega
  let k := ⌈A * log q⌉₊
  refine ⟨k+k,?_⟩
  intro d hd
  have hd₂ : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd₁ := (show (1:ℝ) ≤ 2 by norm_num).trans hd₂
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q from hq)
  change ((q ^ testLength n d : ℕ) : ℝ) ≤ _
  rw [Nat.cast_pow]
  calc
    (q : ℝ) ^ testLength n d ≤ (2 * (d : ℝ))^k := by
      apply (log_le_log_iff (pow_pos hq₀ _) (by positivity)).mp
      rw [log_pow,log_pow]
      calc
        _ ≤ A * log (2 * d) * log q :=
          mul_le_mul_of_nonneg_right (ha d hd) (log_natCast_nonneg q)
        _ = A * log q * log (2 * d) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _)
          (log_nonneg (show 1 ≤ 2 * (d : ℝ) by linarith))
    _ ≤ ((d : ℝ) * d)^k := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hd₂ (Nat.cast_nonneg d)) _
    _ = _ := by rw [mul_pow,pow_add]

theorem testCoefficient_nonneg (d : ℕ) (hn : 1 ≤ n) : 0 ≤ testCoefficient n d := by
  unfold testCoefficient
  have hγ := testGamma_pos hn
  have hlog := log_natCast_nonneg (testDimension n d)
  positivity

/-- The coefficient is bounded by a polynomial in d uniformly in the
ambient dimensions. Its constant is absorbed into the exponent using d ≥ 2. -/
theorem testCoefficient_poly (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, ∀ d : ℕ, 2 ≤ d → testCoefficient n d ≤ (d : ℝ)^k := by
  obtain ⟨k,hk⟩ := testDimension_poly n hn
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (2 + 4 / testGamma n) (show (1:ℝ) < 2 by norm_num)
  refine ⟨l + (k+1),?_⟩
  intro d hd
  have hd₂ : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd₁ := (show (1:ℝ) ≤ 2 by norm_num).trans hd₂
  have h₀ := testGamma_pos hn
  have hr := hk d hd
  have h₂ : (2:ℝ)^testLength n d ≤ testDimension n d := by
    exact_mod_cast testDimension_ge d hn
  have hR := (pow_pos (show 0 < (2:ℝ) by norm_num) _).trans_le h₂
  have hlog : log (testDimension n d) ≤ (d : ℝ)^k :=
    (log_le_sub_one_of_pos hR).trans ((sub_le_self _ zero_le_one).trans hr)
  have hhead : 2^(testLength n d + 1) * √(d : ℝ) ≤ 2 * (d : ℝ)^(k+1) := by
    rw [pow_succ,pow_succ]
    have h := mul_le_mul (h₂.trans hr) (sqrt_le_self_iff.mpr (.inr hd₁))
      (sqrt_nonneg _) (pow_nonneg (Nat.cast_nonneg d) k)
    linarith only [h]
  have htail : 3 + (d : ℝ) * log (testDimension n d) ≤ 4 * (d : ℝ)^(k+1) := by
    have h := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg d)
    have h' : 1 ≤ (d : ℝ)^(k+1) := one_le_pow₀ hd₁
    rw [pow_succ] at h' ⊢
    linarith only [h,h']
  calc
    testCoefficient n d ≤ 2 * (d : ℝ)^(k+1) + (4 * (d : ℝ)^(k+1)) / testGamma n :=
      add_le_add hhead (div_le_div_of_nonneg_right htail h₀.le)
    _ = (2 + 4 / testGamma n) * (d : ℝ)^(k+1) := by ring
    _ ≤ (d : ℝ)^l * (d : ℝ)^(k+1) := mul_le_mul_of_nonneg_right
      (hl.le.trans (pow_le_pow_left₀ (by norm_num) hd₂ _)) (by positivity)
    _ = _ := by rw [← pow_add]

/-- Entropy computed using singular values before division by the norm Z. -/
def spectralEntropy (q : ι → ℝ) (Z : ℝ) : ℝ :=
  finiteEntropy (fun i => q i ^ 2 / Z ^ 2)

/-- Small-side estimate of Theorem S1.1 for a positive cap. Here E is the
original cut error, s the cap, and Z the norm after capping the compressed
tensor. All spectral input, including strong subadditivity, is explicit. -/
theorem testCondition.smallSide_le [DecidableEq ι]
    {C : Fin (testLength n d) → Finset (Fin d)} (hn : 1 ≤ n)
    (hC : testCondition n (testTheta n) C)
    {S : Finset (Fin d)} (hs : 1 ≤ S.card) (hsn : S.card ≤ n)
    (hsize : Fintype.card ι ≤ (testDimension n d)^d)
    {ε E s Z : ℝ} (hε : 0 ≤ ε) (hZ : 0 < Z)
    (hE : E ≤ 2^(testLength n d + 1) * √(d : ℝ) * ε + Z)
    (q : Finset (Fin d) → ι → ℝ) (hq : ∀ i, 0 ≤ q Sᶜ i)
    (hmass : ∀ B, ∑ i, q B i ^ 2 = Z ^ 2) (hatom : ∃ a, q ∅ a = Z)
    (hsub : ∀ A B, spectralEntropy (q (A ∪ B)) Z + spectralEntropy (q (A ∩ B)) Z ≤
      spectralEntropy (q A) Z + spectralEntropy (q B) Z)
    (hcap : ∀ i, q Sᶜ i ≤ s)
    (htop : ∃ t : Finset ι, n + 1 ≤ t.card ∧ ∀ i ∈ t, q Sᶜ i = s)
    (htail : ∀ j, S ⊆ C j → ∃ t : Finset ι, t.card ≤ n ∧
      ∑ i ∈ tᶜ, q (C j)ᶜ i ^ 2 ≤ ε^2) :
    E ≤ testCoefficient n d * ε := by
  let p := fun (B : Finset (Fin d)) i => q B i ^ 2 / Z ^ 2
  have hZ' := pow_pos hZ 2
  have hp (B i) : 0 ≤ p B i := div_nonneg (sq_nonneg _) hZ'.le
  have hmass' (B) : ∑ i, p B i = 1 := by
    unfold p
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv,hmass,div_self hZ'.ne']
  have hatom' : ∃ a, p ∅ a = 1 := by
    obtain ⟨a,ha⟩ := hatom
    exact ⟨a,by unfold p; rw [ha,div_self hZ'.ne']⟩
  obtain ⟨t,ht,hsat⟩ := htop
  have hbound : ((n : ℝ) + 1) * s^2 ≤ Z^2 := by
    calc
      _ ≤ (t.card : ℝ) * s^2 := mul_le_mul_of_nonneg_right
        (by exact_mod_cast ht) (sq_nonneg s)
      _ = ∑ _i ∈ t, s^2 := by rw [sum_const,nsmul_eq_mul]
      _ = ∑ i ∈ t, q Sᶜ i ^ 2 := sum_congr rfl fun i hi => by rw [hsat i hi]
      _ ≤ ∑ i, q Sᶜ i ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => sq_nonneg _)
      _ = _ := hmass _
  have hmax (i) : p Sᶜ i ≤ ((n : ℝ) + 1)⁻¹ := by
    unfold p
    rw [← one_div, div_le_div_iff₀ hZ' (by positivity), one_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hq i) (hcap i) 2)
      (by positivity)).trans hbound
  have htail' (j) (hj : S ⊆ C j) : ∃ t : Finset ι, t.card ≤ n ∧
      ∑ i ∈ tᶜ, p (C j)ᶜ i ≤ (ε / Z)^2 := by
    obtain ⟨r,hr,hq'⟩ := htail j hj
    refine ⟨r,hr,?_⟩
    unfold p
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, ← div_eq_mul_inv, div_pow]
    exact div_le_div_of_nonneg_right hq' hZ'.le
  have hR : 1 ≤ testDimension n d :=
    (one_le_pow₀ (show 1 ≤ (2:ℕ) by decide)).trans (testDimension_ge d hn)
  have h := hC.entropy_test hn hs hsn hR hsize p hp hmass' hatom' hsub hmax hε hZ htail'
  unfold testCoefficient
  rw [add_mul]
  exact hE.trans (add_le_add_right h _)

/-- When the compressed cut has zero tail, the compression error alone
suffices. No spectral hypotheses are needed in this case. -/
theorem testCoefficient_zeroTail (hn : 1 ≤ n) {ε E : ℝ} (hε : 0 ≤ ε)
    (hE : E ≤ 2^(testLength n d + 1) * √(d : ℝ) * ε) :
    E ≤ testCoefficient n d * ε := by
  apply hE.trans
  apply mul_le_mul_of_nonneg_right _ hε
  apply le_add_of_nonneg_right
  exact div_nonneg (add_nonneg (by norm_num)
    (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))) (testGamma_pos hn).le

/-- Uniform polynomial bound in the squared-error convention of the main theorem. -/
theorem testCoefficient_sq (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, ∀ d : ℕ, 2 ≤ d → ∀ ε E : ℝ, 0 ≤ ε → 0 ≤ E →
      E ≤ testCoefficient n d * ε → E^2 ≤ (d : ℝ)^k * ε^2 := by
  obtain ⟨k,hk⟩ := testCoefficient_poly n hn
  refine ⟨k*2,?_⟩
  intro d hd ε E hε hE h
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ hE (h.trans (mul_le_mul_of_nonneg_right (hk d hd) hε)) 2

end SimApprox
end
end

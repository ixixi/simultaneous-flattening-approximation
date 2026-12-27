module

public import SimApprox.Products.Recompute

/-! # Inversion in the individual primary components

The weighted contraction at a site is P + K. Its inverse in the corner
with identity P is a finite geometric sum, projected onto P. The correction
to P factors through K, which also controls products of different inverses.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products
open scoped ComplexConjugate

variable {r : ℕ} {H ι α : Type} [Fintype H] [Fintype α]

namespace Sites

variable (F : Sites ι α H r)

structure Commuting [DecidableEq H] : Prop extends F.Valid where
  orth : ∀ h j, F.P h * F.P j = if h = j then F.P h else 0
  pair : ∀ i a j b, Commute (F.B i a) (F.B j b)

def K (h : H) (i : ι) : Mat r := ∑ a, conj (F.w h i a) • F.N h i a

def J (h : H) (i : ι) : Mat r := F.P h + F.K h i

def invJ (h : H) (i : ι) : Mat r :=
  (∑ b ∈ Finset.range r, (-F.K h i) ^ b) * F.P h

def correction (h : H) (i : ι) : Mat r := F.invJ h i - F.P h

variable {F}

theorem Valid.N_eq (hf : F.Valid) (h : H) (i : ι) (a : α) :
    F.N h i a = F.B i a * F.P h - F.w h i a • F.P h := by
  rw [hf.decomp,add_sub_cancel_left]

theorem Valid.K_right (hf : F.Valid) (h : H) (i : ι) : F.K h i * F.P h = F.K h i := by
  rw [K, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.smul_mul,hf.N_eq,Matrix.sub_mul,Matrix.mul_assoc,Matrix.smul_mul,hf.idem]

theorem Valid.K_left (hf : F.Valid) (h : H) (i : ι) : F.P h * F.K h i = F.K h i := by
  rw [K, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_smul_comm,hf.N_eq,Matrix.mul_sub,← Matrix.mul_assoc,(hf.comm h i a).eq,
    Matrix.mul_assoc,mul_smul_comm,hf.idem]

theorem Valid.J_eq (hf : F.Valid) (h : H) (i : ι) :
    F.J h i = ∑ a, conj (F.w h i a) • (F.B i a * F.P h) := by
  have hw : ∑ a, conj (F.w h i a) * F.w h i a = 1 := by
    have he := vecNorm_sq (F.w h i)
    rw [hf.unit,one_pow] at he
    calc
      _ = ((∑ a, ‖F.w h i a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun a _ => by
          rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
      _ = _ := by rw [← he,Complex.ofReal_one]
  simp only [hf.decomp,smul_add,smul_smul,Finset.sum_add_distrib,← Finset.sum_smul,hw,
    one_smul,J,K]

omit [Fintype H] in
private theorem kill_K (h : H) (L : List ι) (A : Mat r)
    (hz : ∀ M : List (Mat r), (∀ X ∈ M, ∃ i a, X = F.N h i a) →
      M.length = L.length → A * M.prod = 0) :
    A * (L.map (F.K h)).prod = 0 := by
  induction L generalizing A with
  | nil => exact hz [] (by simp) rfl
  | cons i L ih =>
    rw [List.map_cons,List.prod_cons,K,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [Matrix.smul_mul,mul_smul_comm,← Matrix.mul_assoc A]
    suffices he : A * F.N h i a * (L.map (F.K h)).prod = 0 by rw [he,smul_zero]
    apply ih
    intro M hm hl
    rw [Matrix.mul_assoc, ← List.prod_cons]
    apply hz _ _ (by simp [hl])
    intro X hx
    rcases List.mem_cons.mp hx with he|he
    · exact ⟨i,a,he⟩
    exact hm X he

theorem Valid.K_prod_zero (hf : F.Valid) (h : H) (L : List ι) (hl : L.length = r) :
    (L.map (F.K h)).prod = 0 := by
  rw [← Matrix.one_mul (L.map _).prod]
  apply kill_K
  intro M hm he
  rw [Matrix.one_mul]
  exact hf.nil h M hm (he.trans hl)

theorem Valid.K_pow_zero (hf : F.Valid) (h : H) (i : ι) : F.K h i ^ r = 0 := by
  simpa using hf.K_prod_zero h (List.replicate r i) (by simp)

theorem Valid.invJ_right (hf : F.Valid) (h : H) (i : ι) : F.invJ h i * F.P h = F.invJ h i := by
  rw [invJ,Matrix.mul_assoc,hf.idem]

theorem Valid.invJ_left (hf : F.Valid) (h : H) (i : ι) : F.P h * F.invJ h i = F.invJ h i := by
  have hc : Commute (F.P h) (F.K h i) := (hf.K_left h i).trans (hf.K_right h i).symm
  have hs := Commute.sum_right (Finset.range r) (fun b => (-F.K h i)^b)
    (F.P h) (fun b _ => hc.neg_right.pow_right b)
  rw [invJ,← Matrix.mul_assoc,hs.eq,Matrix.mul_assoc,hf.idem]

theorem Valid.J_mul_invJ (hf : F.Valid) (h : H) (i : ι) :
    F.J h i * F.invJ h i = F.P h := by
  have hz : (-F.K h i)^r = 0 := by rw [neg_pow,hf.K_pow_zero,mul_zero]
  calc
    _ = (1 - -F.K h i) * F.invJ h i := by
      rw [J,Matrix.add_mul,hf.invJ_left,sub_neg_eq_add,Matrix.add_mul,Matrix.one_mul]
    _ = _ := by
      rw [invJ,← Matrix.mul_assoc,mul_neg_geom_sum,hz,sub_zero,Matrix.one_mul]

theorem Valid.invJ_mul_J (hf : F.Valid) (h : H) (i : ι) :
    F.invJ h i * F.J h i = F.P h := by
  have hz : (-F.K h i)^r = 0 := by rw [neg_pow,hf.K_pow_zero,mul_zero]
  have hc : Commute (F.P h) (1 - -F.K h i) :=
    (Commute.one_right _).sub_right
      (show Commute (F.P h) (F.K h i) from (hf.K_left h i).trans (hf.K_right h i).symm).neg_right
  calc
    _ = F.invJ h i * (1 - -F.K h i) := by
      rw [J,Matrix.mul_add,hf.invJ_right,sub_neg_eq_add,Matrix.mul_add,Matrix.mul_one]
    _ = _ := by
      rw [invJ,Matrix.mul_assoc,hc.eq,← Matrix.mul_assoc,geom_sum_mul_neg,hz,sub_zero,
        Matrix.one_mul]

theorem Valid.correction_eq (hf : F.Valid) (h : H) (i : ι) :
    F.correction h i = -(F.K h i * F.invJ h i) := by
  have he := hf.J_mul_invJ h i
  rw [J,Matrix.add_mul,hf.invJ_left] at he
  rw [correction,← he,sub_add_cancel_left]

theorem Valid.commute_K (hf : F.Valid) {X : Mat r} (h : H) (i : ι)
    (hp : Commute X (F.P h)) (hb : ∀ a, Commute X (F.B i a)) :
    Commute X (F.K h i) := by
  apply Commute.sum_right
  intro a _
  rw [hf.N_eq]
  exact (((hb a).mul_right hp).sub_right (hp.smul_right _)).smul_right _

theorem Valid.commute_invJ (hf : F.Valid) {X : Mat r} (h : H) (i : ι)
    (hp : Commute X (F.P h)) (hb : ∀ a, Commute X (F.B i a)) :
    Commute X (F.invJ h i) :=
  (Commute.sum_right _ _ _ (fun b _ => (hf.commute_K h i hp hb).neg_right.pow_right b)).mul_right hp

variable [DecidableEq H]

theorem Commuting.pp (hf : F.Commuting) (h g : H) : Commute (F.P h) (F.P g) := by
  by_cases he : h = g
  · subst g; exact Commute.refl _
  show _ * _ = _ * _
  simp [hf.orth,he,Ne.symm he]

theorem Commuting.p_invJ (hf : F.Commuting) (h g : H) (i : ι) :
    Commute (F.P h) (F.invJ g i) :=
  hf.toValid.commute_invJ g i (hf.pp h g) (hf.comm h i)

theorem Commuting.b_invJ (hf : F.Commuting) (i : ι) (a : α) (h : H) (j : ι) :
    Commute (F.B i a) (F.invJ h j) :=
  hf.toValid.commute_invJ h j (hf.comm h i a).symm (hf.pair i a j)

theorem Commuting.invJ_invJ (hf : F.Commuting) (h g : H) (i j : ι) :
    Commute (F.invJ h i) (F.invJ g j) :=
  hf.toValid.commute_invJ g j (hf.p_invJ g h i).symm (fun a => (hf.b_invJ j a h i).symm)

/-- Any r corrections to the inverse factors have zero product, because
one factor K can be collected from each position. -/
theorem Commuting.correction_prod_zero (hf : F.Commuting) (h : H) (L : List ι)
    (hl : L.length = r) : (L.map (F.correction h)).prod = 0 := by
  have hprod (l : List ι) : (l.map (F.correction h)).prod =
      (l.map (F.K h)).prod * (l.map fun i => -F.invJ h i).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hc : Commute (-F.invJ h i) (l.map (F.K h)).prod := by
        apply Commute.list_prod_right
        intro A hA
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
        exact (hf.toValid.commute_K h j (hf.p_invJ h h i).symm
          (fun a => (hf.b_invJ j a h i).symm)).neg_left
      simp only [List.map_cons,List.prod_cons,ih,hf.toValid.correction_eq]
      rw [← mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (-F.invJ h i), hc.eq]
      simp only [Matrix.mul_assoc]
  rw [hprod,hf.toValid.K_prod_zero h L hl,zero_mul]

end Sites
end SimApprox.Products
end
end

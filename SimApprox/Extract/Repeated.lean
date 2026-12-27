module

public import SimApprox.Extract.Groups

/-! # Commutation via a second disjoint group (Lemma 4.2) -/

@[expose] public section
noncomputable section
namespace SimApprox
open Filter Finset Matrix

variable {F : Type} [NormedField F] {k r t : ℕ}

private theorem mul_entry_bound (P Q : Matrix (Fin r) (Fin r) F)
    {M N : ℝ} (hP : ∀ i j, ‖P i j‖ ≤ M) (hQ : ∀ i j, ‖Q i j‖ ≤ N) (x y : Fin r) :
    ‖(P * Q) x y‖ ≤ r * (M * N) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => M*N) fun i _ => ?_).trans_eq ?_)
  · exact (norm_mul _ _).trans_le
      (mul_le_mul (hP x i) (hQ i y) (norm_nonneg _) ((norm_nonneg _).trans (hP x i)))
  · simp

theorem interpolated_commutator (P Q : Matrix (Fin r) (Fin r) F)
    (T : Fin k → Matrix (Fin r) (Fin r) F) (c : Fin k → F)
    {M B η δ : ℝ} (hP : ∀ i j, ‖P i j‖ ≤ M) (hc : ∀ i, ‖c i‖ ≤ B)
    (hq : ∀ x y, ‖Q x y - ∑ i, T i x y * c i‖ ≤ η)
    (ht : ∀ i x y, ‖(P * T i - T i * P) x y‖ ≤ δ) (x y : Fin r) :
    ‖(P * Q - Q * P) x y‖ ≤ (η * (2 * r * M)) + δ * (k * B) := by
  let A := ∑ i, c i • T i
  have ha : ∀ i j, ‖(Q - A) i j‖ ≤ η := by
    intro i j
    simpa only [A,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      mul_comm (c _)] using hq i j
  have he : P * Q - Q * P = (P * (Q - A) - (Q - A) * P) +
      ∑ i, c i • (P * T i - T i * P) := by
    simp only [A,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sum,Matrix.sum_mul,
      Matrix.mul_smul,Matrix.smul_mul,smul_sub,sum_sub_distrib]
    abel
  rw [he,Matrix.add_apply,Matrix.sub_apply,Matrix.sum_apply]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_)
    ((norm_sum_le _ _).trans ?_))
  · exact (add_le_add (mul_entry_bound _ _ hP ha x y)
      (mul_entry_bound _ _ ha hP x y)).trans_eq (by ring)
  · have hf : ∀ i, ‖(c i • (P * T i - T i * P)) x y‖ ≤ B * δ := by
      intro i
      rw [Matrix.smul_apply,smul_eq_mul,norm_mul]
      exact mul_le_mul (hc i) (ht i x y) (norm_nonneg _) ((norm_nonneg _).trans (hc i))
    exact (sum_le_sum fun i _ => hf i).trans_eq (by simp; ring)

variable {I J : ℕ → Type} [∀ j, DecidableEq (I j)] {ρ M δ : ℕ → ℝ}

/-- Store the entries of each matrix as a single column. -/
def generatorColumns {β : Type} (G : β → Matrix (Fin r) (Fin r) F) :
    Matrix (Fin r × Fin r) β F :=
  Matrix.of fun z v => G v z.1 z.2

theorem repeated_spans (hr : 0 < r) (hρ : IsScale ρ)
    (G : (j : ℕ) → J j → Matrix (Fin r) (Fin r) F)
    (site : (j : ℕ) → J j → Finset (I j)) (hs : ∀ j v, (site j v).card ≤ 1)
    (hid : ∀ j, ∃ v, site j v = ∅ ∧ G j v = 1) (E : (j : ℕ) → Finset (I j))
    (hm : Moderate ρ M) (hM : ∀ j v x y, ‖G j v x y‖ ≤ M j)
    (hd : Small ρ δ) (hc : ∀ j v w, Disjoint (site j v) (E j) →
      Disjoint (site j w) (E j) → Disjoint (site j v) (site j w) →
      ∀ x y, ‖(G j v * G j w - G j w * G j v) x y‖ ≤ δ j) :
    let s := r^2
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (l : ℕ) (D : (j : ℕ) → Finset (I (φ j)))
      (p : (j : ℕ) → Fin (2*s) → Fin l → J (φ j))
      (c : (j : ℕ) → Fin (2*s) → J (φ j) → Fin l → F) (B η : ℕ → ℝ)
      (T : ℕ → Fin l → Matrix (Fin r) (Fin r) F),
      1 ≤ l ∧ l ≤ s ∧ Moderate (ρ ∘ φ) B ∧ Small (ρ ∘ φ) η ∧
      (∀ j, E (φ j) ⊆ D j ∧ (D j).card ≤ (E (φ j)).card + 2*s^3 ∧
        SpanGroups (generatorColumns (G (φ j))) (site (φ j)) (D j) (p j) (c j) (B j) (η j)) ∧
      (∃ b, ∀ j i, T j i = G (φ j) (p j b i)) ∧
      (∀ a x y, Moderate (ρ ∘ φ) (fun j => ‖T j a x y‖)) ∧
      ∀ a b x y, Small (ρ ∘ φ) (fun j => ‖(T j a * T j b - T j b * T j a) x y‖) := by
  intro s
  let z : Fin r := ⟨0,hr⟩
  have h0 : ∀ j, ∃ u v, site j v = ∅ ∧ generatorColumns (G j) u v = 1 := by
    intro j
    obtain ⟨v,hv,hg⟩ := hid j
    exact ⟨(z,z),v,hv,by change G j v z z = 1; rw [hg,Matrix.one_apply_eq]⟩
  obtain ⟨φ,hφ,l,D,p,c,B,η,hl,hk,hB,hη,hh⟩ :=
    repeated_groups (2*s) hρ (fun j => generatorColumns (G j)) site hs h0 E hm
      (fun j i v => hM j v i.1 i.2)
  have hcard : Fintype.card (Fin r × Fin r) = s := by simp [s,sq]
  have hq := hρ.subseq hφ
  have hpos : 0 < s := pow_pos hr _
  let u : Fin (2*s) := ⟨0,by omega⟩
  let v : Fin (2*s) := ⟨1,by omega⟩
  refine ⟨φ,hφ,l,D,p,c,B,η,fun j i => G (φ j) (p j u i),hl,hk.trans_eq hcard,hB,hη,
    ?_,⟨u,fun _ _ => rfl⟩,?_,?_⟩
  · intro j
    refine ⟨(hh j).1,((hh j).2.1.trans_eq ?_), (hh j).2.2⟩
    rw [hcard]
    ring
  · intro a x y
    apply (hm.subseq hφ).mono hq
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (hM _ _ x y).trans (le_abs_self _)
  intro a b x y
  apply ((hη.mul_moderate ((moderate_const hq (2 * r)).mul (hm.subseq hφ) hq) hq).add
    ((hd.subseq hφ).mul_moderate ((moderate_const hq l).mul hB hq) hq) hq).mono
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  have hg := (hh j).2.2
  refine le_trans ?_ (le_abs_self _)
  refine interpolated_commutator _ _ (fun i => G (φ j) (p j v i)) _
    (hM _ _) (hg.coeff v (p j u b)) (fun x y => hg.error v _ (hg.available u b) (x,y)) ?_ x y
  intro i
  apply hc _ _ _ ((hg.available u a).mono_right (hh j).1)
    ((hg.available v i).mono_right (hh j).1)
  exact (pivotSites_disjoint _ _ _).mp
    (((pivotSites_disjoint _ _ _).mp (hg.separate (show u ≠ v by
      intro he
      exact zero_ne_one (congrArg Fin.val he))) a).symm) i |>.symm

end SimApprox
end
end

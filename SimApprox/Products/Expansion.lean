module

public import SimApprox.Products.ArrayNorm

/-! # Expansion with a bounded number of centered factors

The term of degree k collects the choices of k sites carrying the
centered matrix N. The recursion retains the order of all matrix
factors. Mixed nilpotence at degree r closes the recursion after r terms.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products

variable {r d : ℕ} {α : Type}

/-- An ordered product, including the identity when d is zero. -/
def longProduct (B : Fin d → α → Mat r) (a : Fin d → α) : Mat r :=
  (List.ofFn fun i => B i (a i)).prod

/-- The projected product in a single component. -/
def componentProduct (B : Fin d → α → Mat r) (P : Mat r) (a : Fin d → α) : Mat r :=
  longProduct B a * P

def rest {β : Type} (f : Fin (d+1) → β) (i : Fin d) := f i.succ

/-- The left multiplier A annihilates all products of k centered factors.
Repeated coordinates and arbitrary orders are allowed. -/
def Kills (A : Mat r) (N : Fin d → α → Mat r) (k : ℕ) : Prop :=
  ∀ L : List (Mat r), (∀ M ∈ L, ∃ i a, M = N i a) → L.length = k → A * L.prod = 0

/-- The algebraic data for a single component. -/
structure Component (B : Fin d → α → Mat r) (P : Mat r)
    (w : Fin d → α → ℂ) (N : Fin d → α → Mat r) : Prop where
  idem : P * P = P
  comm : ∀ i a, Commute P (B i a)
  decomp : ∀ i a, B i a * P = w i a • P + N i a
  nil : Kills 1 N r

theorem Kills.restrict {A : Mat r} {N : Fin (d+1) → α → Mat r} {k : ℕ}
    (h : Kills A N k) : Kills A (rest N) k := by
  intro L hm hl
  apply h L _ hl
  intro M hM
  obtain ⟨i,a,ha⟩ := hm M hM
  exact ⟨i.succ,a,ha⟩

theorem Kills.step {A : Mat r} {N : Fin (d+1) → α → Mat r} {k : ℕ}
    (h : Kills A N (k+1)) (a : α) : Kills (A * N 0 a) (rest N) k := by
  intro L hm hl
  rw [Matrix.mul_assoc, ← List.prod_cons]
  apply h _ _ (by simp [hl])
  intro M hM
  rcases List.mem_cons.mp hM with he|he
  · exact ⟨0,a,he⟩
  obtain ⟨i,b,hb⟩ := hm M he
  exact ⟨i.succ,b,hb⟩

theorem Component.rest {B : Fin (d+1) → α → Mat r} {P : Mat r}
    {w : Fin (d+1) → α → ℂ} {N : Fin (d+1) → α → Mat r}
    (h : Component B P w N) : Component (rest B) P (rest w) (rest N) :=
  ⟨h.idem, fun i => h.comm i.succ, fun i => h.decomp i.succ, h.nil.restrict⟩

/-- Terms grouped by the number of centered sites. -/
def degree (P : Mat r) : {d : ℕ} → (Fin d → α → ℂ) → (Fin d → α → Mat r) →
    ℕ → (Fin d → α) → Mat r
  | 0, _, _, 0 => fun _ => P
  | 0, _, _, _+1 => 0
  | _+1, w, N, 0 => consScalar (w 0) (degree P (rest w) (rest N) 0)
  | _+1, w, N, k+1 => consScalar (w 0) (degree P (rest w) (rest N) (k+1)) +
      consMul (N 0) (degree P (rest w) (rest N) k)

/-- No term of degree k survives to the right of a multiplier that
annihilates all centered words of length k. -/
theorem degree_killed (P : Mat r) (w : Fin d → α → ℂ) (N : Fin d → α → Mat r)
    (A : Mat r) (k : ℕ) (h : Kills A N k) (a : Fin d → α) :
    A * degree P w N k a = 0 := by
  induction d generalizing A k with
  | zero =>
    cases k with
    | zero =>
      have ha := h [] (by simp) rfl
      rw [List.prod_nil, Matrix.mul_one] at ha
      rw [ha, zero_mul]
    | succ k => simp [degree]
  | succ d ih =>
    cases k with
    | zero =>
      rw [degree,consScalar,mul_smul_comm,ih _ _ _ _ h.restrict, smul_zero]
    | succ k =>
      rw [degree,Pi.add_apply,consScalar,consMul,Matrix.mul_add,mul_smul_comm,
        ih _ _ _ _ h.restrict, ← Matrix.mul_assoc A, ih _ _ _ _ (h.step _), smul_zero, zero_add]

private theorem degree_sum_succ (P : Mat (r+1)) (w : Fin (d+1) → α → ℂ)
    (N : Fin (d+1) → α → Mat (r+1)) (h : Kills 1 N (r+1)) (a : Fin (d+1) → α) :
    let S := ∑ k ∈ Finset.range (r+1), degree P (rest w) (rest N) k (rest a)
    ∑ k ∈ Finset.range (r+1), degree P w N k a = w 0 (a 0) • S + N 0 (a 0) * S := by
  let D (k) := degree P (rest w) (rest N) k (rest a)
  have hn : N 0 (a 0) * D r = 0 := by
    have hx := degree_killed P (rest w) (rest N) _ r (h.step (a 0)) (rest a)
    rwa [Matrix.one_mul] at hx
  have hw : w 0 (a 0) • (∑ k ∈ Finset.range (r+1), D k) =
      (∑ k ∈ Finset.range r, w 0 (a 0) • D (k+1)) + w 0 (a 0) • D 0 := by
    rw [Finset.sum_range_succ',smul_add,Finset.smul_sum]
  have hm : N 0 (a 0) * (∑ k ∈ Finset.range (r+1), D k) =
      ∑ k ∈ Finset.range r, N 0 (a 0) * D k := by
    rw [Finset.sum_range_succ,Matrix.mul_add,hn,add_zero,Finset.mul_sum]
  change _ = w 0 (a 0) • (∑ k ∈ Finset.range (r+1), D k) +
    N 0 (a 0) * (∑ k ∈ Finset.range (r+1), D k)
  rw [hw,hm,Finset.sum_range_succ',add_right_comm,← Finset.sum_add_distrib]
  simp only [degree,Pi.add_apply,consScalar,consMul,D]
  rfl

/-- Exact truncation on a primary component. -/
theorem component_expansion (hr : 0 < r) {B : Fin d → α → Mat r} {P : Mat r}
    {w : Fin d → α → ℂ} {N : Fin d → α → Mat r} (h : Component B P w N) :
    componentProduct B P = ∑ k ∈ Finset.range r, degree P w N k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  funext a
  rw [Finset.sum_apply]
  induction d with
  | zero =>
    rw [Finset.sum_range_succ']
    simp [componentProduct,longProduct,degree]
  | succ d ih =>
    have htail := ih h.rest (rest a)
    have ht : Commute P (longProduct (rest B) (rest a)) := by
      apply Commute.list_prod_right
      intro A hA
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
      exact h.comm _ _
    let X := componentProduct (rest B) P (rest a)
    have he : P * X = X := by
      unfold X componentProduct
      rw [← Matrix.mul_assoc,ht.eq,Matrix.mul_assoc,h.idem]
    rw [degree_sum_succ P w N h.nil a]
    rw [← htail]
    have hf : componentProduct B P a = B 0 (a 0) * X := by
      unfold X componentProduct longProduct
      rw [List.ofFn_succ,List.prod_cons,Matrix.mul_assoc]
      rfl
    rw [hf]
    change _ = w 0 (a 0) • X + N 0 (a 0) * X
    calc
      _ = B 0 (a 0) * P * X := by rw [Matrix.mul_assoc,he]
      _ = _ := by rw [h.decomp, Matrix.add_mul, Matrix.smul_mul,he]

end SimApprox.Products
end
end

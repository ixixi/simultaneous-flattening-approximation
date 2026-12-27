module

public import SimApprox.Products.DualBounds

/-! # Oblique projections on arrays of rows

Contract the selected sites against the dual matrices and restore them
with the normalized matrices. Packing one label into the row index is
an isometry. In packed coordinates the full operator on d+1 sites first
acts on that label and then on the other d sites.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products
open Matrix

variable {r d : ℕ} {E α H ι : Type}
abbrev Rows (E : Type) (r : ℕ) := Matrix E (Fin r) ℂ

def prepend (x : α) (a : Fin d → α) : Fin (d+1) → α :=
  Fin.cons (α := fun _ : Fin (d+1) => α) x a

def pack (X : (Fin (d+1) → α) → Rows E r) (a : Fin d → α) : Rows (α × E) r :=
  Matrix.of fun p k => X (prepend p.1 a) p.2 k

def pick (x : α) (M : Rows (α × E) r) : Rows E r :=
  Matrix.of fun i k => M (x,i) k

theorem pick_mul (x : α) (M : Rows (α × E) r) (N : Mat r) :
    pick x (M * N) = pick x M * N := rfl

theorem pick_sum {γ : Type} [Fintype γ] (x : α) (M : γ → Rows (α × E) r) :
    pick x (∑ i, M i) = ∑ i, pick x (M i) := by
  ext
  simp only [pick,Matrix.sum_apply,Matrix.of_apply]

theorem pick_pack (x : α) (X : (Fin (d+1) → α) → Rows E r) (a : Fin d → α) :
    pick x (pack X a) = X (prepend x a) := rfl

theorem pick_ext {M N : Rows (α × E) r} (h : ∀ x, pick x M = pick x N) : M = N := by
  ext ⟨x,i⟩ k
  exact congrArg (fun L => L i k) (h x)

theorem update_prepend_zero (x y : α) (a : Fin d → α) :
    Function.update (prepend x a) 0 y = prepend y a := by
  funext i
  cases i using Fin.cases <;> simp [prepend]

theorem update_prepend_succ (x y : α) (a : Fin d → α) (i : Fin d) :
    Function.update (prepend x a) i.succ y = prepend x (Function.update a i y) := by
  funext j
  cases j using Fin.cases <;> simp [prepend,Function.update_apply,Ne.symm (Fin.succ_ne_zero i)]

variable [Fintype α]

theorem rowNorm_pack [Fintype E] (X : (Fin (d+1) → α) → Rows E r) :
    rowNorm (pack X) = rowNorm X := by
  unfold rowNorm
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => α)).sum_comp (fun a => matrixSqF (X a)),
    Fintype.sum_prod_type,Finset.sum_comm (f := fun x b => matrixSqF
      (X (Fin.consEquiv (fun _ : Fin (d+1) => α) (x,b))))]
  simp only [matrixSqF, Fintype.sum_prod_type]
  rfl

namespace Sites

variable [Fintype H] (F : Sites ι α H r)

/-- Projection at one selected site. -/
def projectAt (e : Fin d → ι) (i : Fin d) (X : (Fin d → α) → Rows E r)
    (a : Fin d → α) : Rows E r :=
  (∑ b, X (Function.update a i b) * F.dual.B (e i) b) * F.B (e i) (a i)

/-- The recovered row matrix C, prior to restoring the labels. -/
def coefficient (e : Fin d → ι) (X : (Fin d → α) → Rows E r) :=
  contractRows X (F.dual.block e)

/-- The simultaneous projection in contraction and restoration form. -/
def project (e : Fin d → ι) (X : (Fin d → α) → Rows E r) (a : Fin d → α) : Rows E r :=
  F.coefficient e X * F.block e a

theorem project_sub (e : Fin d → ι) (X Y : (Fin d → α) → Rows E r) :
    F.project e (X-Y) = F.project e X - F.project e Y := by
  funext a
  simp only [project,coefficient,contractRows,Pi.sub_apply,Matrix.sub_mul,Finset.sum_sub_distrib]

theorem projectAt_sub (e : Fin d → ι) (i : Fin d) (X Y : (Fin d → α) → Rows E r) :
    F.projectAt e i (X-Y) = F.projectAt e i X - F.projectAt e i Y := by
  funext a
  simp only [projectAt,Pi.sub_apply,Matrix.sub_mul,Finset.sum_sub_distrib]

theorem pack_projectAt (e : Fin (d+1) → ι) (i : Fin d)
    (X : (Fin (d+1) → α) → Rows E r) :
    pack (F.projectAt e i.succ X) = F.projectAt (rest e) i (pack X) := by
  funext a
  apply pick_ext
  intro x
  rw [pick_pack]
  simp only [projectAt, pick_mul, pick_sum, pick_pack, update_prepend_succ]
  simp only [prepend,Fin.cons_succ,rest]

omit [Fintype H] [Fintype α] in
theorem block_prepend (e : Fin (d+1) → ι) (x : α) (a : Fin d → α) :
    F.block e (prepend x a) = F.B (e 0) x * F.block (rest e) a := by
  simp only [block,longProduct,List.ofFn_succ,prepend,Fin.cons_zero,Fin.cons_succ,
    List.prod_cons,rest]

theorem coefficient_succ (e : Fin (d+1) → ι) (X : (Fin (d+1) → α) → Rows E r) :
    F.coefficient e X =
      ∑ a : Fin d → α, (∑ b, X (prepend b a) * F.dual.B (e 0) b) * F.dual.block (rest e) a := by
  unfold coefficient contractRows
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => α)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  change X (prepend b a) * F.dual.block e (prepend b a) = _
  rw [block_prepend, Matrix.mul_assoc]

variable {F} [DecidableEq H]

theorem Commuting.b_dual_block (hf : F.Commuting) (i : ι) (x : α)
    (e : Fin d → ι) (a : Fin d → α) : Commute (F.B i x) (F.dual.block e a) := by
  apply Commute.list_prod_right
  intro A hA
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hA
  exact hf.b_dual _ _ _ _

theorem Commuting.pack_project (hf : F.Commuting) (e : Fin (d+1) → ι)
    (X : (Fin (d+1) → α) → Rows E r) :
    pack (F.project e X) = F.project (rest e) (pack (F.projectAt e 0 X)) := by
  funext a
  apply pick_ext
  intro x
  rw [pick_pack,project,F.block_prepend, ← Matrix.mul_assoc,project,pick_mul]
  congr 1
  rw [F.coefficient_succ,Matrix.sum_mul]
  unfold coefficient contractRows
  rw [pick_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [pick_mul,pick_pack,projectAt]
  simp only [update_prepend_zero]
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ (F.B _ _), (hf.b_dual_block _ _ _ _).eq]
  simp [prepend]

theorem Commuting.projectAt_fixes (hf : F.Commuting) (e : Fin d → ι)
    (i : Fin d) (X : (Fin d → α) → Rows E r)
    (h : ∀ a, ∃ Y : Rows E r, ∀ b, X (Function.update a i b) = Y * F.B (e i) b) :
    F.projectAt e i X = X := by
  funext a
  obtain ⟨Y,hy⟩ := h a
  have ha := hy (a i)
  rw [Function.update_eq_self] at ha
  unfold projectAt
  simp only [hy,Matrix.mul_assoc,← Matrix.mul_sum, hf.resolution, Matrix.mul_one]
  exact ha.symm

end Sites
end SimApprox.Products
end
end

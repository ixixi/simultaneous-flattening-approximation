module

public import SimApprox.Core.Kernel

/-! # Commuting generators with a word matrix of rank greater than four

Four square-zero matrix units and the identity give five independent
columns of the all-exceptional cut. Each of the five matrices is also
a product of labels on two three-dimensional sites.
-/

@[expose] public section
noncomputable section
namespace SimApprox.CommutingExample
open Matrix

abbrev Letter := Fin 2 × Fin 2
abbrev Choice := Option Letter
abbrev Pair := Option (Fin 2) × Option (Fin 2)
abbrev W := Word Letter (4 ^ 2)

variable (K : Type) [Field K]

/-- The four matrix units in the upper-right two-by-two block. -/
def gen (a : Letter) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.single (Fin.castAdd 2 a.1) (Fin.natAdd 2 a.2) 1

def direction : Choice → Matrix (Fin 4) (Fin 4) K
  | none => 1
  | some a => gen K a

def entry : Choice → Fin 4 × Fin 4
  | none => (0,0)
  | some a => (Fin.castAdd 2 a.1,Fin.natAdd 2 a.2)

theorem gen_mul (a b : Letter) : gen K a * gen K b = 0 :=
  Matrix.single_mul_single_of_ne _ _ _ _ (by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd,Fin.val_castAdd] at this
    omega) _

theorem commuting (a b : Letter) : Commute (gen K a) (gen K b) := by
  show gen K a * gen K b = gen K b * gen K a
  rw [gen_mul,gen_mul]

theorem entry_direction (a b : Choice) :
    direction K b (entry a).1 (entry a).2 = if a = b then 1 else 0 := by
  rcases a with _|⟨x,y⟩ <;> rcases b with _|⟨z,w⟩
  · simp [direction,Matrix.one_apply,entry]
  · rw [ite_eq_right (by simp)]
    apply Matrix.single_apply_of_ne
    intro h
    have h' := congrArg Fin.val h.2
    simp [entry] at h'
  · rw [ite_eq_right (by simp)]
    apply Matrix.one_apply_ne
    intro h
    have h' := congrArg Fin.val h
    simp [entry] at h'
    omega
  · simp only [direction,gen,entry,Matrix.single_apply,Option.some.injEq,Prod.mk.injEq]
    congr 1
    apply propext
    simp [Fin.ext_iff,eq_comm]

theorem independent : LinearIndependent K (direction K) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc a
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M (entry a).1 (entry a).2) hc
  simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,entry_direction,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.zero_apply] using h

def chosenWord : Choice → W
  | none => emptyWord _ _
  | some a => ⟨⟨1,by decide⟩,fun _ => a⟩

theorem eval_chosen (b : Choice) : wordEval (gen K) (chosenWord b) = direction K b := by
  cases b <;> simp [chosenWord,direction,wordEval,emptyWord,List.ofFn_succ]

theorem span :
    (Algebra.adjoin K (Set.range (gen K))).toSubmodule =
      Submodule.span K (Set.range (direction K)) := by
  rw [← words_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    unfold wordEval
    generalize List.ofFn w.2 = l
    match l with
    | [] => exact Submodule.subset_span (Set.mem_range_self (f := direction K) none)
    | [a] =>
      simp only [List.map_cons,List.map_nil,List.prod_singleton]
      exact Submodule.subset_span (Set.mem_range_self (f := direction K) (some a))
    | a :: b :: l =>
      simp only [List.map_cons,List.prod_cons,← Matrix.mul_assoc,gen_mul,zero_mul]
      exact Submodule.zero_mem _
  · apply Submodule.span_mono
    rintro _ ⟨b,rfl⟩
    exact ⟨chosenWord b,eval_chosen K b⟩

/-- Both exceptional indices lie on the row side. The other side has
the empty multi-index, represented by Unit. -/
def kernel : Matrix ((Fin 4 × Fin 4) × W) (Unit × W) K :=
  wordKernel (gen K) 1 1 (fun u _ => u.1) (fun u _ => u.2)

def selectRow (a : Choice) : (Fin 4 × Fin 4) × W := (entry a,emptyWord _ _)

theorem kernel_minor :
    (kernel K).submatrix selectRow (fun b => ((),chosenWord b)) = 1 := by
  ext a b
  simp only [kernel,selectRow,wordKernel,Matrix.submatrix_apply,Matrix.of_apply,wordEval_empty,
    eval_chosen,Matrix.mulVec,dotProduct,Matrix.one_apply,ite_mul,mul_ite,
    one_mul,mul_one,zero_mul,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,entry_direction]

theorem kernel_rank : 5 ≤ (kernel K).rank := by
  have h := (kernel K).rank_submatrix_le selectRow (fun b => ((),chosenWord b))
  rw [kernel_minor,Matrix.rank_one] at h
  simpa [Choice,Letter] using h

/-- Site 0 has labels I, E₁₃, E₁₄ and site 1 has labels I, E₂₃, E₂₄. -/
def site (i : Fin 2) : Option (Fin 2) → Matrix (Fin 4) (Fin 4) K
  | none => 1
  | some j => gen K (i,j)

def block (p : Pair) := site K 0 p.1 * site K 1 p.2

def selectPair : Choice → Pair
  | none => (none,none)
  | some (i,j) => if i = 0 then (some j,none) else (none,some j)

theorem read_direction (a : Choice) : block K (selectPair a) = direction K a := by
  rcases a with _|⟨i,j⟩
  · simp [block,selectPair,direction,site]
  fin_cases i <;> simp [block,selectPair,direction,site]

/-- Use two sites on each side of a cut of the actual model. -/
def siteCut : Matrix ((Fin 4 × Fin 4) × Pair) Pair K :=
  Matrix.of fun p q => (block K p.2 * block K q) p.1.1 p.1.2

theorem siteCut_rank : 5 ≤ (siteCut K).rank := by
  let rows : Choice → (Fin 4 × Fin 4) × Pair := fun a => (entry a,selectPair none)
  have he : (siteCut K).submatrix rows selectPair = 1 := by
    ext a b
    simp only [siteCut,rows,Matrix.submatrix_apply,Matrix.of_apply,read_direction,
      show direction K none = 1 from rfl,Matrix.one_mul,entry_direction,Matrix.one_apply]
  have h := (siteCut K).rank_submatrix_le rows selectPair
  rw [he,Matrix.rank_one] at h
  simpa [Choice,Letter] using h

end SimApprox.CommutingExample
end
end

module

public import SimApprox.Finish.Generators
public import SimApprox.Products.Fitted

/-! # Passing the simultaneous slice error to the original array -/

@[expose] public section
noncomputable section
namespace SimApprox.SliceStage
open Matrix Finset Products Filter

variable {d n r g : ℕ} {F : Type} [RCLike F] {X : Arr F (fun _ : Fin d => n)}
  {a₀ : Fin n} {γ c R ε : ℝ} {E : Finset (Fin d)} (Y : SliceStage X r a₀ γ c R ε)
  (f : ScalarView F)

theorem changed_apply (a : FullIdx (fun _ : Fin d => n)) :
    f.map (Y.changed a) =
      dotProduct (Y.rowsComplex f (fun i => a (Y.e i).val))
        (Y.frameComplex f (fun i => a i.val)) := by
  have he : complementCoordinates n Y.e (fun i => a (Y.e i).val) =
      (split_equiv _ Y.P a).2 := by
    funext i
    change a (Y.e (Y.e.symm i)).val = _
    rw [Y.e.apply_symm_apply]
    rfl
  have hh := congrArg (fun M => M (fun i => a (Y.e i).val) (split_equiv _ Y.P a).1) Y.changed_rows
  dsimp only [referenceRows,submatrix_apply,transpose_apply,Equiv.refl_apply] at hh
  rw [he,flat_apply_split] at hh
  rw [hh,Matrix.mul_apply,map_sum]
  simp only [dotProduct,map_mul]
  rfl

theorem model_error (h : Disjoint Y.P E) (s : Fin g ≃ ↥((Y.P ∪ E)ᶜ))
    (C : Matrix (Coord (fun _ => n) E) (Fin r) ℂ)
    (A : Coord (fun _ => n) (Y.P ∪ E)ᶜ → Mat r) :
    let Z := sliceRows (remainingOrder Y.e n h s) (Y.rowsComplex f)
    sqF (f.map ∘ Y.changed - tensorModel C (Y.frameComplex f) A) ≤
      rowNorm (Z - fun a => C * A ((blockCoord n s).symm a)) ^ 2 * r := by
  intro Z
  let V := fun a => Z a - C * A ((blockCoord n s).symm a)
  let e := (split_equiv (fun _ => n) (Y.P ∪ E)).trans
    (Equiv.prodCongr (splitUnion _ h) (blockCoord n s))
  let M := fun a => V a * (Y.frameComplex f)ᵀ
  let u := fun t : (Coord (fun _ => n) Y.P × Coord (fun _ => n) E) × (Fin g → Fin n) =>
    ‖M t.2 t.1.2 t.1.1‖ ^ 2
  have he : sqF (f.map ∘ Y.changed - tensorModel C (Y.frameComplex f) A) =
      ∑ x, u (e x) := by
    refine sum_congr rfl fun x _ => ?_
    let a := (split_equiv (fun _ => n) (Y.P ∪ E)ᶜ x).1
    change ‖f.map (Y.changed x) - tensorModel C (Y.frameComplex f) A x‖^2 =
      ‖M (blockCoord n s a) (fun i => x i.val) (fun i => x i.val)‖^2
    rw [changed_apply]
    unfold M V
    rw [Equiv.symm_apply_apply,Matrix.sub_mul,Matrix.sub_apply]
    have hz : Z (blockCoord n s a) (fun i => x i.val) =
        Y.rowsComplex f (fun i => x (Y.e i).val) := by
      funext k
      change Y.rowsComplex f (remainingOrder Y.e n h s
        (fun i => x (s i).val,fun i => x i.val)) k = _
      rw [remainingOrder_restrict]
    rw [Matrix.mul_apply,hz,Matrix.mul_assoc]
    rfl
  rw [he,e.sum_comp,Fintype.sum_prod_type,sum_comm,rowNorm_sq,sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  exact (matrixSqF_mul_le (V a) (Y.frameComplex f)ᵀ).trans_eq (by
    rw [matrixSqF_transpose,frameComplex_norm]
    rfl)

end SimApprox.SliceStage
end
end

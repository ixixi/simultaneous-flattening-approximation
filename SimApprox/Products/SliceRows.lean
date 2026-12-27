module

public import SimApprox.Products.Simultaneous
public import SimApprox.Products.Real
public import SimApprox.Extract.SliceFamily

/-! # Reindexing slice estimates as full row estimates

A bijection packs all exceptional coordinates into a single row index.
It only needs to intertwine changes of a single active label. Each slice
defect then appears exactly once in the full squared Frobenius norm.
-/

@[expose] public section
noncomputable section
namespace SimApprox.Products
open Matrix

variable {q g n r : ℕ} {E : Type}

/-- The new index consists of the active labels and the residual row index. -/
def sliceRows (p : ((Fin g → Fin n) × E) ≃ FullIdx (fun _ : Fin q => n))
    (Y : Matrix (FullIdx (fun _ : Fin q => n)) (Fin r) ℂ)
    (a : Fin g → Fin n) : Rows E r := Matrix.of fun b k => Y (p (a,b)) k

/-- An ordering of the active coordinates outside a set D. -/
def sliceOrder (n : ℕ) {D : Finset (Fin q)} (e : Fin g ≃ ↥Dᶜ) :
    ((Fin g → Fin n) × Coord (fun _ => n) D) ≃ FullIdx (fun _ : Fin q => n) :=
  ((Equiv.prodComm _ _).trans
    (Equiv.prodCongr (Equiv.refl _) (complementCoordinates n e))).trans
      (split_equiv _ D).symm

theorem sliceOrder_update (n : ℕ) {D : Finset (Fin q)} (e : Fin g ≃ ↥Dᶜ)
    (a : Fin g → Fin n) (b : Coord (fun _ => n) D) (i : Fin g) (x : Fin n) :
    sliceOrder n e (Function.update a i x,b) =
      Function.update (sliceOrder n e (a,b)) (e i).val x := by
  funext k
  by_cases hk : k ∈ D
  · have hki : k ≠ (e i).val := fun h => Finset.mem_compl.mp (e i).property (h ▸ hk)
    rw [Function.update_of_ne hki]
    change (split_equiv _ D).symm (b,_) k = (split_equiv _ D).symm (b,_) k
    dsimp only [split_equiv,Equiv.coe_fn_symm_mk]
    rw [dite_eq_left hk,dite_eq_left hk]
  obtain ⟨j,hj⟩ := e.surjective ⟨k,Finset.mem_compl.mpr hk⟩
  have hkj : k = (e j).val := (congrArg Subtype.val hj).symm
  subst k
  have hj' (a : Fin g → Fin n) : sliceOrder n e (a,b) (e j).val = a j := by
    change (split_equiv _ D).symm (b,complementCoordinates n e a) (e j).val = _
    dsimp only [split_equiv,Equiv.coe_fn_symm_mk]
    rw [dite_eq_right hk]
    change a (e.symm (e j)) = _
    rw [e.symm_apply_apply]
  by_cases he : j = i
  · subst j
    rw [hj',Function.update_self,Function.update_self]
  rw [hj',Function.update_of_ne he,Function.update_of_ne
    (show (e j).val ≠ (e i).val from fun h => he (e.injective (Subtype.ext h))),hj']

variable (p : ((Fin g → Fin n) × E) ≃ FullIdx (fun _ : Fin q => n))
    (site : Fin g → Fin q)
    (hp : ∀ a b i x, p (Function.update a i x,b) = Function.update (p (a,b)) (site i) x)
    (Y : Matrix (FullIdx (fun _ : Fin q => n)) (Fin r) ℂ)

theorem sliceRows_real (hy : ∀ a k, (Y a k).im = 0) :
    ∀ a b k, (sliceRows p Y a b k).im = 0 :=
  fun a b => hy (p (a,b))

variable [Fintype E]

theorem sliceRows_norm : rowNorm (sliceRows p Y) = frob Y := by
  unfold rowNorm frob matrixSqF
  rw [← p.sum_comp (fun u => ∑ k, ‖Y u k‖ ^ 2),Fintype.sum_prod_type]
  rfl

private def sliceAt (n : ℕ) (s : Fin q) :
    (Fin n × Coord (fun _ : Fin q => n) {s}ᶜ) ≃ FullIdx (fun _ : Fin q => n) :=
  (Equiv.prodCongr (singletonCoord (fun _ => n) s).symm (Equiv.refl _)).trans
    (split_equiv _ {s}).symm

private theorem sliceAt_self (s : Fin q) (x : Fin n) (v : Coord (fun _ => n) {s}ᶜ) :
    sliceAt n s (x,v) s = x := by
  change (split_equiv _ {s}).symm ((singletonCoord (fun _ => n) s).symm x,v) s = _
  dsimp only [split_equiv,Equiv.coe_fn_symm_mk]
  rw [dite_eq_left (Finset.mem_singleton_self s)]
  rfl

private theorem sliceAt_update (s : Fin q) (x y : Fin n) (v : Coord (fun _ => n) {s}ᶜ) :
    Function.update (sliceAt n s (x,v)) s y = sliceAt n s (y,v) := by
  funext i
  by_cases hi : i = s
  · subst i; rw [Function.update_self,sliceAt_self]
  rw [Function.update_of_ne hi]
  change (split_equiv _ {s}).symm ((singletonCoord (fun _ => n) s).symm x,v) i =
    (split_equiv _ {s}).symm ((singletonCoord (fun _ => n) s).symm y,v) i
  dsimp only [split_equiv,Equiv.coe_fn_symm_mk]
  rw [dite_eq_right (mt Finset.mem_singleton.mp hi),dite_eq_right (mt Finset.mem_singleton.mp hi)]

include hp

theorem sliceRows_defect (i : Fin g) (a₀ : Fin n) (M : Fin n → Mat r) :
    rowNorm (sliceRows p Y - fromBase (sliceRows p Y) i a₀ M) ^ 2 =
      ∑ x, matrixSqF (siteSlice Y (site i) x - siteSlice Y (site i) a₀ * M x) := by
  let s := site i
  let R : Matrix (FullIdx (fun _ : Fin q => n)) (Fin r) ℂ := Matrix.of fun u k =>
    Y u k - ∑ l, Y (Function.update u s a₀) l * M (u s) l k
  have h (a b) : p (a,b) s = a i := by
    have hv := congrFun (hp a b i (a i)) s
    rw [Function.update_eq_self,Function.update_self] at hv
    exact hv
  have hr : sliceRows p Y - fromBase (sliceRows p Y) i a₀ M = sliceRows p R := by
    funext a
    ext b k
    simp only [R,Pi.sub_apply,fromBase,sliceRows,Matrix.sub_apply,Matrix.of_apply,
      Matrix.mul_apply,h,hp]
    rfl
  rw [hr,sliceRows_norm,frob_sq]
  unfold matrixSqF
  rw [← (sliceAt n s).sum_comp (fun u => ∑ k, ‖R u k‖ ^ 2),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro k _
  simp only [R,Matrix.of_apply,sliceAt_self,sliceAt_update,Matrix.sub_apply,Matrix.mul_apply]
  rfl

theorem sliceRows_defect_le (i : Fin g) (a₀ : Fin n) (M N : Fin n → Mat r)
    {ε : ℝ} (h : ∀ x, matrixSqF
      (siteSlice Y (site i) x - siteSlice Y (site i) a₀ * M x) ≤ ε) :
    rowNorm (sliceRows p Y - fromBase (sliceRows p Y) i a₀ N) ≤
      √(n * ε) + frob Y * arrayNorm (M-N) := by
  let S := siteSlice Y (site i)
  let V := fun (A : Fin n → Mat r) x => S a₀ * A x
  have he : rowNorm (sliceRows p Y - fromBase (sliceRows p Y) i a₀ N) =
      rowNorm (S - V N) := by
    apply (sq_eq_sq₀ (rowNorm_nonneg _) (rowNorm_nonneg _)).mp
    rw [sliceRows_defect p site hp,rowNorm_sq]
    rfl
  rw [he]
  apply (rowNorm_triangle _ (V M) _).trans
  apply add_le_add
  · rw [← Real.sqrt_sq (rowNorm_nonneg _),rowNorm_sq]
    apply Real.sqrt_le_sqrt
    simpa only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ (fun x => matrixSqF ((S - V M) x)) ε (fun x _ => h x)
  have hv : V M - V N = V (M-N) := by
    funext x
    simp only [Pi.sub_apply,V,Matrix.mul_sub]
  rw [hv]
  exact (rowNorm_restore (S a₀) (M-N)).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (siteSlice_sqF_le _ _ _)) (arrayNorm_nonneg _))

end SimApprox.Products
end
end

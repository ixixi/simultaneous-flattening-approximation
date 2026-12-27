module

public import SimApprox.Cut.SmallCuts
public import SimApprox.Cut.Local
public import SimApprox.Extract.Pad

/-! # Changing the local dimensions in the reference cut

A tensor supported on the columns of a product frame can be transported
in both directions with no loss in any cut budget. A simultaneous witness
in the new coordinates can be transported back at the same cost.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {F : Type} [RCLike F] {d n : ℕ} {b m : Fin d → ℕ}

private theorem sqF_col (A : Matrix (FullIdx m) Unit F) :
    sqF (A.col ()) = matrixSqF A := by
  simp [sqF, matrixSqF, Matrix.col]

theorem sqF_mapAxes_frame (D : ∀ i, Matrix (Fin (m i)) (Fin (b i)) F)
    (hD : (rowMap D)ᴴ * rowMap D = 1) (X Y : Arr F b) :
    sqF (mapAxes D X - mapAxes D Y) = sqF (X-Y) := by
  let A := Matrix.replicateCol Unit X
  let B := Matrix.replicateCol Unit Y
  change sqF ((rowMap D * A - rowMap D * B).col ()) = sqF ((A-B).col ())
  rw [sqF_col, sqF_col, ← Matrix.mul_sub, matrixSqF_frame _ hD]

theorem sqF_mapAxes_adjoint (D : ∀ i, Matrix (Fin (m i)) (Fin (b i)) F)
    (hD : (rowMap D)ᴴ * rowMap D = 1) (X Y : Arr F m) :
    sqF (mapAxes (fun i => (D i)ᴴ) X - mapAxes (fun i => (D i)ᴴ) Y) ≤ sqF (X-Y) := by
  let A := Matrix.replicateCol Unit X
  let B := Matrix.replicateCol Unit Y
  let Q := rowMap (fun i => (D i)ᴴ)
  change sqF ((Q * A - Q * B).col ()) ≤ sqF ((A-B).col ())
  dsimp only [Q]
  rw [sqF_col, sqF_col, ← Matrix.mul_sub, ← rowMap_adjoint]
  exact matrixSqF_adjoint_frame _ hD _

theorem mapAxes_frame_left (D : ∀ i, Matrix (Fin (m i)) (Fin (b i)) F)
    (hD : (rowMap D)ᴴ * rowMap D = 1) (X : Arr F b) :
    mapAxes (fun i => (D i)ᴴ) (mapAxes D X) = X := by
  let A := Matrix.replicateCol Unit X
  change (rowMap (fun i => (D i)ᴴ) * (rowMap D * A)).col () = A.col ()
  rw [← rowMap_adjoint, ← Matrix.mul_assoc, hD, Matrix.one_mul]

theorem cutwise_frame_iff (D : ∀ i, Matrix (Fin (m i)) (Fin (b i)) F)
    (hD : (rowMap D)ᴴ * rowMap D = 1) (X : Arr F b) (k : ℕ) (η : ℝ) :
    Cutwise k (mapAxes D X) η ↔ Cutwise k X η := by
  constructor
  · intro h S
    obtain ⟨Y,hr,he⟩ := h S
    refine ⟨mapAxes (fun i => (D i)ᴴ) Y, (rank_flat_mapAxes _ S _).trans hr, ?_⟩
    have hc := (sqF_mapAxes_adjoint D hD (mapAxes D X) Y).trans he
    rwa [mapAxes_frame_left D hD] at hc
  intro h S
  obtain ⟨Y,hr,he⟩ := h S
  exact ⟨mapAxes D Y, (rank_flat_mapAxes D S _).trans hr,
    (sqF_mapAxes_frame D hD _ _).trans_le he⟩

theorem singleton_frame (Y : Arr F m) (h : ∀ i, (flat {i} Y).rank ≤ n) :
    ∃ (b : Fin d → ℕ) (D : ∀ i, Matrix (Fin (m i)) (Fin (b i)) F) (X : Arr F b),
      (∀ i, b i ≤ n) ∧ (rowMap D)ᴴ * rowMap D = 1 ∧ mapAxes D X = Y := by
  let A := Matrix.replicateCol Unit Y
  have hr (i : Fin d) : (rowCut {i} A).rank ≤ n := by
    change ((flat {i} Y).submatrix id (Prod.snd (α := Unit))).rank ≤ n
    exact (Matrix.rank_submatrix_le _ _ _).trans (h i)
  obtain ⟨b,D,hb,hD,he⟩ := compress_rows (k := n) (η := 0) A
    (fun i => ⟨A, hr i, by simp [matrixSqF]⟩)
  rw [mul_zero] at he
  have hf := sub_eq_zero.mp ((matrixSqF_eq_zero _).mp (le_antisymm he (matrixSqF_nonneg _)))
  exact ⟨b,D,((rowMap D)ᴴ * A).col (),hb,hD,congrArg (fun M => Matrix.col M ()) hf.symm⟩

theorem sqF_frame (D : ∀ i, Matrix (Fin (m i)) (Fin (b i)) F)
    (hD : (rowMap D)ᴴ * rowMap D = 1) (X : Arr F b) :
    sqF (mapAxes D X) = sqF X := by
  have h0 : mapAxes D 0 = 0 := by ext; simp [mapAxes]
  simpa only [h0, sub_zero] using sqF_mapAxes_frame D hD X 0

/-- Change every local dimension to n, and allow any common witness
to be decoded in the original coordinates. -/
theorem bounded_coordinates (Y : Arr F m) (h : ∀ i, (flat {i} Y).rank ≤ n) :
    ∃ W : Arr F (fun _ : Fin d => n), sqF W = sqF Y ∧
      (∀ k η, Cutwise k W η ↔ Cutwise k Y η) ∧
      ∀ V : Arr F (fun _ : Fin d => n), AllCuts n V →
        ∃ Z : Arr F m, AllCuts n Z ∧ sqF (Y-Z) ≤ sqF (W-V) := by
  obtain ⟨b,D,X,hb,hD,rfl⟩ := singleton_frame Y h
  obtain ⟨E,hE⟩ := padding_frame (F := F) hb
  refine ⟨mapAxes E X, (sqF_frame E hE X).trans (sqF_frame D hD X).symm,
    fun k η => (cutwise_frame_iff E hE X k η).trans (cutwise_frame_iff D hD X k η).symm,?_⟩
  intro V hV
  let V' := mapAxes (fun i => (E i)ᴴ) V
  refine ⟨mapAxes D V', (hV.mapAxes (fun i => (E i)ᴴ)).mapAxes D, ?_⟩
  rw [sqF_mapAxes_frame D hD]
  have he := sqF_mapAxes_adjoint E hE (mapAxes E X) V
  rwa [mapAxes_frame_left E hE] at he

end SimApprox
end
end

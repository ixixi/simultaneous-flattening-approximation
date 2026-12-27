module

public import SimApprox.Finish.Scalars
public import SimApprox.Products.SliceErrors

/-! # The selected generators in original axis coordinates -/

@[expose] public section
noncomputable section
namespace SimApprox.SliceStage
open Finset Products Matrix

variable {d n r : ℕ} {F : Type} [RCLike F]
  {X : Arr F (fun _ : Fin d => n)} {a₀ : Fin n} {γ c R ε : ℝ}
  (Y : SliceStage X r a₀ γ c R ε) (f : ScalarView F)

def excluded (D : Finset (Fin Y.Pᶜ.card)) := D.map (axisEmbedding Y.e)

def active (D : Finset (Fin Y.Pᶜ.card)) := (Y.P ∪ Y.excluded D)ᶜ

def support (v : Y.Label) := (Y.site v).map (axisEmbedding Y.e)

def localMatrix (v : Y.Label) : Mat r := (Y.generator v).map f.map

def rowsComplex := (rowMap Y.D * Y.U).map f.map

def frameComplex := Y.L.map f.map

variable {D : Finset (Fin Y.Pᶜ.card)}

def label (h : Y.E ⊆ D) (i : ↥(Y.active D)) (a : Fin n) : Y.Label :=
  some (⟨regularPosition Y.e i,mem_compl.mpr
    (fun he => regularPosition_available Y.e i (h he))⟩,a)

theorem support_label (h : Y.E ⊆ D) (i : ↥(Y.active D)) (a : Fin n) :
    Y.support (Y.label h i a) = {i.val} := by
  simp only [label,support,site,map_singleton]
  rw [axisEmbedding_regular Y.e i]

theorem label_available (h : Y.E ⊆ D) (i : ↥(Y.active D)) (a : Fin n) :
    Disjoint (Y.support (Y.label h i a)) (Y.active D)ᶜ := by
  rw [support_label,disjoint_singleton_left]
  exact fun he => mem_compl.mp he i.property

theorem labels (h : Y.E ⊆ D) :
    SiteLabels (Y.localMatrix f) Y.support (Y.label h) a₀ := by
  constructor
  · intro i
    change (Y.M (regularPosition Y.e i) a₀).map f.map = 1
    rw [Y.fit.one,← RingHom.mapMatrix_apply,map_one]
  rintro (_|⟨j,a⟩) hv
  · exact .inl ⟨by simp [support,site],map_one f.map.mapMatrix⟩
  right
  simp only [support,site,map_singleton,disjoint_singleton_left,notMem_compl] at hv
  let i : ↥(Y.active D) := ⟨axisEmbedding Y.e j.val,hv⟩
  refine ⟨i,by simp only [support,site,map_singleton,i],a,?_⟩
  have he : regularPosition Y.e i = j.val :=
    (axisEmbedding Y.e).injective (axisEmbedding_regular Y.e i)
  exact congrArg some (Prod.ext (Subtype.ext he.symm) rfl)

theorem spans {k t : ℕ} {p : Fin t → Fin k → Y.Label} {coef : Fin t → Y.Label → Fin k → F}
    {B η : ℝ} (hs : SpanGroups (generatorColumns Y.generator) Y.site D p coef B η) :
    SpanGroups (generatorColumns (Y.localMatrix f)) Y.support (Y.active D)ᶜ p
      (fun b v i => f.map (coef b v i)) B η := by
  have h := (f.spanGroups hs).map_sites (axisEmbedding Y.e)
  have hh v : Disjoint (Y.support v) Y.P := (disjoint_axis_map Y.e _).symm
  rw [active,compl_compl]
  exact ⟨fun b i => disjoint_union_right.mpr ⟨hh _,h.available b i⟩,h.separate,h.coeff,
    fun b v hv => h.error b v (disjoint_union_right.mp hv).2⟩

theorem rowsComplex_norm : matrixSqF (Y.rowsComplex f) ≤ 4 := by
  rw [rowsComplex,f.sq,matrixSqF_frame _ (rowMap_frame _ Y.unitary)]
  exact Y.norm

theorem frameComplex_norm : matrixSqF (Y.frameComplex f) = r := by
  rw [frameComplex,f.sq,← Matrix.mul_one Y.L,matrixSqF_frame _ Y.frame]
  simp [matrixSqF,Matrix.one_apply,apply_ite Norm.norm,ite_pow]

theorem rowsComplex_fit (h : Y.E ⊆ D) (i : ↥(Y.active D)) (a : Fin n) :
    matrixSqF (siteSlice (Y.rowsComplex f) (regularPosition Y.e i) a -
      siteSlice (Y.rowsComplex f) (regularPosition Y.e i) a₀ *
        Y.localMatrix f (Y.label h i a)) ≤ ε := by
  let k := regularPosition Y.e i
  have hk : k ∉ Y.E := fun he => regularPosition_available Y.e i (h he)
  have he := Y.fit.error k hk a
  have hh := (f.sq_sub (siteSlice (rowMap Y.D * Y.U) k a)
    (siteSlice (rowMap Y.D * Y.U) k a₀ * Y.M k a)).trans_le he
  rw [Matrix.map_mul] at hh
  exact hh

end SimApprox.SliceStage
end
end

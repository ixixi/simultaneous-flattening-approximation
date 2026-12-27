module

public import SimApprox.Finish.Continuity
public import SimApprox.Products.UnitStability
public import SimApprox.Core.Real

/-! # Exact reconstruction and reality of its entries -/

@[expose] public section
noncomputable section
namespace SimApprox
open Products Matrix
open scoped ComplexConjugate

variable {κ H : Type} {r d : ℕ} {m : Fin d → ℕ} {E P : Finset (Fin d)}

theorem real_matrix_inverse {G : Mat r} (hu : IsUnit G)
    (hg : G.map (starRingEnd ℂ) = G) : (G⁻¹).map (starRingEnd ℂ) = G⁻¹ := by
  have he := G.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det G).mp hu)
  apply hu.mul_right_inj.mp
  rw [he]
  have hh := congrArg (starRingEnd ℂ).mapMatrix he
  rw [map_mul,map_one,RingHom.mapMatrix_apply,hg] at hh
  exact hh

theorem tensorModel_real (C : Matrix (Coord m E) (Fin r) ℂ) (L : Matrix (Coord m P) (Fin r) ℂ)
    (A : Coord m (P ∪ E)ᶜ → Mat r)
    (hc : C.map (starRingEnd ℂ) = C) (hl : L.map (starRingEnd ℂ) = L)
    (ha : ∀ a, (A a).map (starRingEnd ℂ) = A a) (u : FullIdx m) :
    (tensorModel C L A u).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  have hc' (e i) : conj (C e i) = C e i := congrArg (fun M => M e i) hc
  have hl' (p i) : conj (L p i) = L p i := congrArg (fun M => M p i) hl
  have ha' (a i k) : conj (A a i k) = A a i k := congrArg (fun M => M i k) (ha a)
  simp only [tensorModel,mulVec,dotProduct,map_sum,map_mul,hc',hl',ha']

theorem tensorModel_exact_rank [Fintype κ] (T : κ → Mat r) (hT : ∀ i k, Commute (T i) (T k))
    (C : Matrix (Coord m E) (Fin r) ℂ) (L : Matrix (Coord m P) (Fin r) ℂ)
    (G : Mat r) (B : (i : ↥((P ∪ E)ᶜ)) → Fin (m i.val) → Algebra.adjoin ℂ (Set.range T))
    (hg : G ∈ Algebra.adjoin ℂ (Set.range T)) (hu : IsUnit G)
    (h : ∀ S ⊆ P ∪ E, (coreMatrix T C L S).rank ≤ r) :
    AllCuts r (tensorModel (C * G⁻¹) L (fun a => (siteProduct T hT B a).val)) := by
  have he : tensorModel (C * G⁻¹) L (fun a => (siteProduct T hT B a).val) =
      exactTensor T C L hT G B := by
    funext a
    unfold tensorModel exactTensor
    rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec (C _)]
    rfl
  rw [he]
  exact exact_rank T C L hT G B hg hu h

end SimApprox
end
end

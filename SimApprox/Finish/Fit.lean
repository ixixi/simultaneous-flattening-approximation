module

public import SimApprox.Finish.Stage

/-! # One array fitting all the good slices of a reference sequence -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Products Finset Filter

variable {F H : Type} [RCLike F] {n r l : ℕ} {d : ℕ → ℕ}
    {X : (j : ℕ) → Arr F (fun _ : Fin (d j) => n)} {a₀ : Fin n} {ρ : ℕ → ℝ}

theorem model_cutwise (hρ : IsScale ρ) {ε : ℕ → ℝ} {m : (j : ℕ) → Fin (d j) → ℕ}
    (U V : (j : ℕ) → Arr ℂ (m j))
    (hu : ∀ j, Cutwise r (U j) (ε j)) (he : Small ρ ε)
    (hv : Small ρ (fun j => sqF (U j - V j))) :
    ∃ δ, Small ρ δ ∧ ∀ j, Cutwise r (V j) (δ j) := by
  refine ⟨_,(moderate_const hρ 2).mul_small (hv.add he hρ) hρ,?_⟩
  intro j S
  obtain ⟨Y,hy,herr⟩ := hu j S
  have hf : sqF (V j - U j) = sqF (U j - V j) := by
    simp only [sqF,Pi.sub_apply,norm_sub_rev]
  refine ⟨Y,hy,(sqF_triangle_sq _ (U j) _).trans ?_⟩
  rw [hf]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl herr) (by norm_num)

namespace PivotStage

variable (f : ScalarView F) (w : (j : ℕ) → PivotStage (X j) a₀ r l) (b : Fin (2*r^2))

theorem local_moderate (hB : Moderate ρ (fun j => (w j).B)) (a : Fin n) (k : Fin l) :
    UniformModerate ρ (fun j i => ‖(w j).localCoeff f b i a k‖) :=
  ⟨_,hB,fun j i => (abs_norm _).trans_le ((w j).coeff_bound f b i a k)⟩

theorem active_moderate (hρ : IsScale ρ) (hd : Moderate ρ (fun j => (d j : ℝ))) :
    Moderate ρ (fun j => ((w j).sizeG : ℝ)) := by
  apply hd.mono hρ
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (Fintype.card_le_of_injective (fun i : ↥(w j).G => i.val)
    Subtype.val_injective).trans_eq (Fintype.card_fin _)

variable [Fintype H] [DecidableEq H] {π : Equiv.Perm H}
    {T : ℕ → Fin l → Mat r} {lam : ℕ → H → Fin l → ℂ} {Q : ℕ → H → Mat r}

theorem fitted_model (hρ : IsScale ρ) (hr : 0 < r)
    (hd : Moderate ρ (fun j => (d j : ℝ)))
    (he : Small ρ (fun j => (w j).ε)) (hB : Moderate ρ (fun j => (w j).B))
    (hη : Small ρ (fun j => (w j).η))
    (ht : ∀ a i k, Small ρ (fun j => ‖(w j).raw f b a i k - T j a i k‖))
    (hT : ∀ a i k, Moderate ρ (fun j => ‖T j a i k‖))
    (hl : ∀ h a, Moderate ρ (fun j => ‖lam j h a‖))
    (hp : ∀ h i k, Moderate ρ (fun j => ‖Q j h i k‖))
    (hx : ∀ j, ((w j).tuple f b (T j) (lam j) (Q j)).Valid f.real π) :
    let x := fun j => (w j).tuple f b (T j) (lam j) (Q j)
    let A := fun j a => (siteProduct (m := fun _ => n) (T j) (hx j).commute
      ((hx j).normalizedLetter ((w j).localCoeff f b) a₀) a).val
    Moderate ρ (fun j => frob (x j).C) ∧ Moderate ρ (fun j => frob (x j).L) ∧
    Small ρ (fun j => sqF (f.map ∘ (w j).Y.changed - tensorModel (x j).C (x j).L (A j))) := by
  intro x A
  have hfit := simultaneous_fitted (I := fun j => ↥(w j).G)
    (E := fun j => Coord (fun _ => n) (w j).E)
    (q := fun j => (w j).Pᶜ.card) (g := fun j => (w j).sizeG)
    (A := fun j => (w j).raw f b) (T := T) (lam := lam) (P := Q)
    (c := fun j => (w j).localCoeff f b) hρ hr (active_moderate w hρ hd) a₀
    (fun j => (w j).order) (fun j => (w j).positions)
    (fun j i => regularPosition (w j).Y.e ((w j).order i))
    (fun j => remainingOrder_update _ _ (w j).disjoint (w j).order)
    (fun j => (w j).Y.rowsComplex f)
    (fun j i a => (w j).A f ((w j).label ((w j).order i) a))
    (fun j => (w j).Y.rowsComplex_norm f)
    (fun j i => ((w j).Y.labels f (w j).sub).base _) he
    (fun j i => (w j).Y.rowsComplex_fit f (w j).sub _)
    (local_moderate f w b hB) hη (fun j i => (w j).letter_error f b _) ht
    (fun j => laws_of_primary (hx j).primary) (fun j => (hx j).commute) hT hl hp
  refine ⟨hfit.1,?_,?_⟩
  · change Moderate ρ (fun j => frob ((w j).Y.frameComplex f))
    simp only [frame_norm]
    exact moderate_const hρ _
  apply ((hfit.2.square hρ).mul_moderate (moderate_const hρ r) hρ).mono
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (sqF_nonneg _)]
  have herr := (w j).Y.model_error f (w j).disjoint (w j).order (x j).C (A j)
  let Z := (w j).system f b (T j) (lam j) (Q j)
  have ha (u) : A j ((blockCoord n (w j).order).symm u) = Z.block (w j).order u := by
    exact (siteProduct_eq_block (T j) (hx j).commute
      ((hx j).normalizedLetter ((w j).localCoeff f b) a₀) Z (fun i a => rfl)
      (w j).order _).trans (congrArg (Z.block (w j).order) (Equiv.apply_symm_apply _ _))
  simp only [ha] at herr
  exact herr.trans (le_abs_self _)

end PivotStage
end SimApprox
end
end

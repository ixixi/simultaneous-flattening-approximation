module

public import SimApprox.Algebra.Grouping
public import SimApprox.Algebra.Transport
public import SimApprox.Algebra.Conjugate

/-! # Corrected generators and primary components in the input basis -/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix Filter
open scoped ComplexConjugate

variable {r : ℕ} {κ H : Type} {ρ : ℕ → ℝ}

/-- In the real case a single involution works on a further subsequence. -/
theorem primary_real_subseq [Fintype H] [DecidableEq H]
    (T : ℕ → κ → Matrix (Fin r) (Fin r) ℂ)
    (lam : ℕ → H → κ → ℂ) (P : ℕ → H → Matrix (Fin r) (Fin r) ℂ)
    (hreal : ∀ j a i k, (T j a i k).im = 0)
    (h : ∀ j, Function.Injective (lam j) ∧ PrimaryDecomposition (T j) (lam j) (P j)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (σ : Equiv.Perm H), Function.Involutive σ ∧
      (∀ j b a, conj (lam (φ j) b a) = lam (φ j) (σ b) a) ∧
      ∀ j b, (P (φ j) b).map (starRingEnd ℂ) = P (φ j) (σ b) := by
  apply fixed_primary_conjugation
  intro j
  obtain ⟨hi,_,hne,_,_,hsum,hc,hp⟩ := h j
  exact primary_conjugation (T j) (lam j) (P j) (hreal j) hi hne hsum hc
    (primary_power_zero _ _ _ hp)

theorem primaryIndex_card (g : Fin r → Fin r) (hg : ∀ i, g (g i) = g i) (hr : 0 < r) :
    1 ≤ Fintype.card (PrimaryIndex g) ∧ Fintype.card (PrimaryIndex g) ≤ r :=
  ⟨Fintype.card_pos_iff.mpr ⟨primaryGroup g hg ⟨0,hr⟩⟩,
    (Fintype.card_le_of_surjective _ (primaryGroup_surjective g hg)).trans_eq (Fintype.card_fin _)⟩

/-- Lemma 5.1 after both corrections. The index set, component count,
and conjugation permutation are fixed along the output subsequence. -/
theorem repair_primary [Fintype κ] (hρ : IsScale ρ) (hr : 0 < r)
    (T : ℕ → κ → Matrix (Fin r) (Fin r) ℂ) (S : Set κ)
    (ht : ∀ a i k, Moderate ρ (fun j => ‖T j a i k‖))
    (hc : ∀ a b i k, Small ρ (fun j => ‖(T j a * T j b - T j b * T j a) i k‖))
    (hs : ∀ a ∈ S, ∀ i k, Small ρ (fun j => (T j a i k).im)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (U : ℕ → κ → Matrix (Fin r) (Fin r) ℂ)
      (g : Fin r → Fin r) (lam : ℕ → PrimaryIndex g → κ → ℂ)
      (P : ℕ → PrimaryIndex g → Matrix (Fin r) (Fin r) ℂ)
      (σ : Equiv.Perm (PrimaryIndex g)),
      (1 ≤ Fintype.card (PrimaryIndex g) ∧ Fintype.card (PrimaryIndex g) ≤ r) ∧
      (∀ a i k, Small (ρ ∘ φ) (fun j => ‖U j a i k - T (φ j) a i k‖)) ∧
      (∀ a i k, Moderate (ρ ∘ φ) (fun j => ‖U j a i k‖)) ∧
      (∀ j a b, Commute (U j a) (U j b)) ∧
      (∀ j a, a ∈ S → ∀ i k, (U j a i k).im = 0) ∧
      (∀ h a, Moderate (ρ ∘ φ) (fun j => ‖lam j h a‖)) ∧
      (∀ h k, h ≠ k → ∃ a, Apart (ρ ∘ φ) (fun j => ‖lam j h a - lam j k a‖)) ∧
      (∀ h i k, Moderate (ρ ∘ φ) (fun j => ‖P j h i k‖)) ∧
      (∀ j, Function.Injective (lam j) ∧ PrimaryDecomposition (U j) (lam j) (P j)) ∧
      (S = Set.univ → Function.Involutive σ ∧
        (∀ j h a, conj (lam j h a) = lam j (σ h) a) ∧
        ∀ j h, (P j h).map (starRingEnd ℂ) = P j (σ h)) := by
  classical
  obtain ⟨f,hf,U,Q,g,hg,hu,hm,hw,hq,htr,hreal,he,ha⟩ := merge_characters hρ T S ht hc hs
  have hρ' := hρ.subseq hf
  obtain ⟨lam,B,hl,hsep,hB,hh⟩ := grouped_primary hρ' hr U Q g hg hm hw hq htr he ha
  let P := fun j h => Q j * B j h * (Q j)ᴴ
  obtain ⟨hmq,hmq'⟩ := moderate_unitary hρ' Q hq
  have hp (h i k) : Moderate (ρ ∘ f) (fun j => ‖P j h i k‖) :=
    moderate_mat_mul hρ' (fun j => Q j * B j h) _ (moderate_mat_mul hρ' Q _ hmq (hB h)) hmq' i k
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp hh
  let t := fun j => j₀ + j
  have ht' : StrictMono t := fun _ _ hij => Nat.add_lt_add_left hij j₀
  have hd (j) : Function.Injective (lam (t j)) ∧
      PrimaryDecomposition (U (t j)) (lam (t j)) (P (t j)) := by
    obtain ⟨hi,h⟩ := hj₀ (t j) (Nat.le_add_right _ _)
    exact ⟨hi,transport_primary _ _ _ (hq (t j)) _ h⟩
  have hconj : ∃ (ψ : ℕ → ℕ) (_ : StrictMono ψ) (σ : Equiv.Perm (PrimaryIndex g)),
      S = Set.univ → Function.Involutive σ ∧
      (∀ j b a, conj (lam (t (ψ j)) b a) = lam (t (ψ j)) (σ b) a) ∧
      ∀ j b, (P (t (ψ j)) b).map (starRingEnd ℂ) = P (t (ψ j)) (σ b) := by
    by_cases h : S = Set.univ
    · obtain ⟨ψ,hψ,σ,hσ⟩ := primary_real_subseq (U ∘ t) (lam ∘ t) (P ∘ t)
        (fun j a => hreal _ a (by simp [h])) hd
      exact ⟨ψ,hψ,σ,fun _ => hσ⟩
    exact ⟨id,strictMono_id,Equiv.refl _,fun h' => (h h').elim⟩
  obtain ⟨ψ,hψ,σ,hσ⟩ := hconj
  have hφ := ht'.comp hψ
  refine ⟨f ∘ (t ∘ ψ),hf.comp hφ,U ∘ (t ∘ ψ),g,lam ∘ (t ∘ ψ),P ∘ (t ∘ ψ),σ,
    primaryIndex_card g hg hr,fun a i k => (hu a i k).subseq hφ,
    fun a i k => (hm a i k).subseq hφ,fun _ => hw _,fun _ => hreal _,
    fun h a => (hl h a).subseq hφ,?_,fun h i k => (hp h i k).subseq hφ,
    fun _ => hd _,hσ⟩
  intro h k hne
  obtain ⟨a,ha⟩ := hsep h k hne
  exact ⟨a,ha.subseq hφ⟩

end SimApprox
end
end

module

public import SimApprox.Finish.Prepare
public import SimApprox.Finish.Readout

/-! # Closing the argument on the reference sequence -/

@[expose] public section
noncomputable section
namespace SimApprox
open Products Matrix Filter Finset

variable {F H : Type} [RCLike F] {n r l : ℕ} {d : ℕ → ℕ}
    {X : (j : ℕ) → Arr F (fun _ : Fin (d j) => n)} {a₀ : Fin n} {ρ δ : ℕ → ℝ}

theorem assemble_model [Fintype H] [DecidableEq H] [Nonempty H] {π : Equiv.Perm H}
    (f : ScalarView F) (hρ : IsScale ρ) (hr : 0 < r) (hn : r ≤ n) (hk : l ≤ r^2)
    (hd : Moderate ρ (fun j => (d j : ℝ))) (hδ : Small ρ δ) (hcut : ∀ j, Cutwise r (X j) (δ j))
    (w : (j : ℕ) → PivotStage (X j) a₀ r l) (b : Fin (2*r^2))
    (he : Small ρ (fun j => (w j).ε)) (hB : Moderate ρ (fun j => (w j).B))
    (hη : Small ρ (fun j => (w j).η))
    (T : ℕ → Fin l → Mat r) (lam : ℕ → H → Fin l → ℂ) (Q : ℕ → H → Mat r)
    (ht : ∀ a i k, Small ρ (fun j => ‖(w j).raw f b a i k - T j a i k‖))
    (hT : ∀ a i k, Moderate ρ (fun j => ‖T j a i k‖))
    (hl : ∀ h a, Moderate ρ (fun j => ‖lam j h a‖))
    (hp : ∀ h i k, Moderate ρ (fun j => ‖Q j h i k‖))
    (ha : ∀ h k, h ≠ k → ∃ a, Apart ρ (fun j => ‖lam j h a - lam j k a‖))
    (hx : ∀ j, ((w j).tuple f b (T j) (lam j) (Q j)).Valid f.real π) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (Y : (j : ℕ) → Arr F (fun _ : Fin (d (φ j)) => n)),
      (∀ j, AllCuts n (Y j)) ∧ Small (ρ ∘ φ) (fun j => sqF (X (φ j) - Y j)) := by
  let x := fun j => (w j).tuple f b (T j) (lam j) (Q j)
  let A := fun j a => (siteProduct (m := fun _ => n) (T j) (hx j).commute
    ((hx j).normalizedLetter ((w j).localCoeff f b) a₀) a).val
  let M := fun j => tensorModel (x j).C (x j).L (A j)
  let Z := fun j => f.map ∘ (w j).Y.changed
  obtain ⟨hC,hL,hdist⟩ := PivotStage.fitted_model f w b hρ hr hd he hB hη ht hT hl hp hx
  obtain ⟨ε,hε,hM⟩ := model_cutwise (m := fun j (_ : Fin (d j)) => n) hρ Z M
    (fun j => f.cutwise ((w j).Y.changed_cutwise (hcut j))) hδ hdist
  have hs (j) (v : (w j).Y.Label) : ((w j).Y.support v).card ≤ 1 := by
    rw [SliceStage.support,card_map]
    exact (w j).Y.site_card v
  obtain ⟨φ,hφ,V,hv,hf,hv'⟩ := finish_readout
    (P := fun j => (w j).P) (E := fun j => (w j).E) (a₀ := a₀)
    (A := fun j => (w j).A f) (site := fun j => (w j).Y.support)
    (p := fun j => (w j).pivot) (c := fun j => (w j).coeff f)
    (label := fun j => (w j).label) hρ (hr.trans_le hn) hr hk hd
    (fun j => (w j).disjoint) (fun j => (w j).card)
    x hx hT hl hp ha hC hL hB hη (fun j => (w j).full_spans f)
    hs (fun j => (w j).Y.labels f (w j).sub) b ht
    (fun h _ _ _ _ => f.fixed h _) hM hε
  change Small ρ (fun j => sqF (Z j - M j)) at hdist
  change Small (ρ ∘ φ) (fun j => sqF (M (φ j) - V j)) at hv'
  have hfinal := small_sqF_trans (m := fun j (_ : Fin (d (φ j))) => n) (hρ.subseq hφ)
    (fun j => Z (φ j)) (fun j => M (φ j)) V (hdist.subseq hφ) hv'
  exact ⟨φ,hφ,recover_model (X := fun j => X (φ j)) (d := d ∘ φ) f hn
    (fun j => w (φ j)) V hv hf hfinal⟩

theorem assemble_pivots (f : ScalarView F) (hρ : IsScale ρ) (hr : 0 < r) (hn : r ≤ n)
    (hk : l ≤ r^2) (hd : Moderate ρ (fun j => (d j : ℝ)))
    (hδ : Small ρ δ) (hcut : ∀ j, Cutwise r (X j) (δ j))
    (w : (j : ℕ) → PivotStage (X j) a₀ r l) (b : Fin (2*r^2))
    (he : Small ρ (fun j => (w j).ε)) (hB : Moderate ρ (fun j => (w j).B))
    (hη : Small ρ (fun j => (w j).η))
    (hm : ∀ a x y, Moderate ρ (fun j => ‖(w j).raw f b a x y‖))
    (hc : ∀ a u x y, Small ρ (fun j =>
      ‖((w j).raw f b a * (w j).raw f b u - (w j).raw f b u * (w j).raw f b a) x y‖)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (Y : (j : ℕ) → Arr F (fun _ : Fin (d (φ j)) => n)),
      (∀ j, AllCuts n (Y j)) ∧ Small (ρ ∘ φ) (fun j => sqF (X (φ j) - Y j)) := by
  obtain ⟨φ,hφ,g,T,lam,Q,π,hne,ht,hT,hl,hp,ha,hx⟩ := prepare_commuting f hρ hr w b hm hc
  obtain ⟨ψ,hψ,Y,hy,hY⟩ := assemble_model (X := fun j => X (φ j)) (d := d ∘ φ)
    f (hρ.subseq hφ) hr hn hk (hd.subseq hφ) (hδ.subseq hφ) (fun j => hcut (φ j))
    (fun j => w (φ j)) b (he.subseq hφ) (hB.subseq hφ) (hη.subseq hφ) T lam Q ht hT hl hp ha hx
  exact ⟨φ ∘ ψ,hφ.comp hψ,Y,hy,hY⟩

end SimApprox
end
end

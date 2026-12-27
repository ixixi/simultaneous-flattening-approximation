module

public import SimApprox.Products.Uniform
public import SimApprox.Products.Stability

/-! # Local entrywise estimates imply a common bound for all subproducts -/

@[expose] public section
noncomputable section
namespace SimApprox.Products
open Filter

variable {ρ : ℕ → ℝ} {I : ℕ → Type} [∀ j, Fintype (I j)] {r : ℕ}
  {H α β : Type} [Fintype H] [Fintype α] [Fintype β]

private theorem moderate_maxAbs (hρ : IsScale ρ) {u : (j : ℕ) → I j → ℝ}
    (hu : UniformModerate ρ u) : Moderate ρ (maxAbs u) := by
  obtain ⟨b,hb,he⟩ := hu
  apply hb.mono hρ
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (maxAbs_nonneg _ _), maxAbs, Finset.sup'_le_iff]
  rintro (_|i) _
  · exact abs_nonneg _
  exact (he j i).trans (le_abs_self _)

/-- One pair of nonnegative envelopes controls the fixed local coordinates
of every component and every site, including empty families of sites. -/
theorem stable_envelopes (hρ : IsScale ρ) (x y : (j : ℕ) → I j → H → β → ℂ)
    (hs : ∀ h b, Stable ρ (fun j i => x j i h b) (fun j i => y j i h b)) :
    ∃ c ε : ℕ → ℝ, Moderate ρ c ∧ Small ρ ε ∧ (∀ j, 0 ≤ c j) ∧ (∀ j, 0 ≤ ε j) ∧
      ∀ j i h, vecNorm (x j i h) ≤ c j ∧ vecNorm (y j i h) ≤ c j ∧
        vecNorm (x j i h - y j i h) ≤ ε j := by
  let b (z : (j : ℕ) → I j → H → β → ℂ) (j : ℕ) (h : H) (a : β) :=
    maxAbs (fun j i => ‖z j i h a‖) j
  let m (z : (j : ℕ) → I j → H → β → ℂ) (j : ℕ) := ∑ h, ∑ a, b z j h a
  have h0 (z j) : 0 ≤ m z j :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => maxAbs_nonneg _ _
  have hle (z j i h) : vecNorm (z j i h) ≤ m z j := by
    refine (vecNorm_le_sum _).trans (le_trans ?_ (Finset.single_le_sum
      (f := fun h => ∑ a, b z j h a)
      (fun _ _ => Finset.sum_nonneg fun _ _ => maxAbs_nonneg _ _) (Finset.mem_univ h)))
    exact Finset.sum_le_sum fun a _ =>
      (le_abs_self _).trans (le_maxAbs (fun j i => ‖z j i h a‖) j i)
  have hm (z : (j : ℕ) → I j → H → β → ℂ)
      (hz : ∀ h a, UniformModerate ρ (fun j i => ‖z j i h a‖)) : Moderate ρ (m z) := by
    apply moderate_sum_fixed hρ Finset.univ (fun j h => ∑ a, b z j h a)
    intro h
    exact moderate_sum_fixed hρ Finset.univ (fun j a => b z j h a)
      (fun a => moderate_maxAbs hρ (hz h a))
  have he : Small ρ (m (x-y)) := by
    apply small_finite_sum (f := fun j h => ∑ a, b (x-y) j h a) hρ
    exact fun h => small_finite_sum (f := fun j a => b (x-y) j h a) hρ
      (fun a => (uniformSmall_iff_maxAbs hρ).mp (hs h a).diff)
  exact ⟨_,_, (hm x fun h a => (hs h a).left).add (hm y fun h a => (hs h a).right) hρ, he,
    fun j => add_nonneg (h0 x j) (h0 y j), h0 _, fun j i h =>
      ⟨(hle x j i h).trans (le_add_of_nonneg_right (h0 _ _)),
       (hle y j i h).trans (le_add_of_nonneg_left (h0 _ _)),hle (x-y) j i h⟩⟩

/-- Input estimates for the normalized sites, expressed entry by entry. -/
structure StableSites (ρ : ℕ → ℝ) {I : ℕ → Type}
    (F F' : (j : ℕ) → Sites (I j) α H r) : Prop where
  proj : ∀ h i k, Stable ρ (fun j (_ : Unit) => (F j).P h i k) (fun j _ => (F' j).P h i k)
  weight : ∀ h a, Stable ρ (fun j i => (F j).w h i a) (fun j i => (F' j).w h i a)
  centered : ∀ h a i k, Stable ρ (fun j b => (F j).N h b a i k) (fun j b => (F' j).N h b a i k)

private theorem vecNorm_matrix (M : Mat r) :
    vecNorm (fun p : Fin r × Fin r => M p.1 p.2) = √(matrixSqF M) := by
  rw [vecNorm, Fintype.sum_prod_type]; rfl

private theorem vecNorm_array (N : α → Mat r) :
    vecNorm (fun p : α × Fin r × Fin r => N p.1 p.2.1 p.2.2) = arrayNorm N := by
  simp only [vecNorm, Fintype.sum_prod_type]; rfl

theorem StableSites.envelopes {F F' : (j : ℕ) → Sites (I j) α H r}
    (hs : StableSites ρ F F') (hρ : IsScale ρ) :
    ∃ c ε : ℕ → ℝ, Moderate ρ c ∧ Small ρ ε ∧
      (∀ j, (F j).Bounded (c j)) ∧ (∀ j, (F' j).Bounded (c j)) ∧
      ∀ j, (F j).Close (F' j) (ε j) := by
  let p (G : (j : ℕ) → Sites (I j) α H r) (j : ℕ) (_ : Unit) (h : H) (b : Fin r × Fin r) :=
    (G j).P h b.1 b.2
  let n (G : (j : ℕ) → Sites (I j) α H r) (j : ℕ) (i : I j) (h : H) (b : α × Fin r × Fin r) :=
    (G j).N h i b.1 b.2.1 b.2.2
  obtain ⟨a,u,ha,hu,ha0,hu0,hp⟩ := stable_envelopes (I := fun _ => Unit) hρ (p F) (p F')
    (fun h b => hs.proj h b.1 b.2)
  obtain ⟨b,v,hb,hv,hb0,hv0,hn⟩ := stable_envelopes hρ (n F) (n F')
    (fun h b => hs.centered h b.1 b.2.1 b.2.2)
  obtain ⟨_,w,_,hw,_,hw0,hw'⟩ := stable_envelopes hρ
    (fun j i h => (F j).w h i) (fun j i h => (F' j).w h i) hs.weight
  let c (j) := 1 + (a j + b j)
  let ε (j) := u j + v j + w j
  have h1 (j) : 1 ≤ c j := le_add_of_nonneg_right (add_nonneg (ha0 j) (hb0 j))
  have ha' (j) : a j ≤ c j := by unfold c; linarith [hb0 j]
  have hb' (j) : b j ≤ c j := by unfold c; linarith [ha0 j]
  refine ⟨c,ε,(moderate_const hρ 1).add (ha.add hb hρ) hρ,(hu.add hv hρ).add hw hρ,
    fun j => ⟨h1 j,?_,?_⟩, fun j => ⟨h1 j,?_,?_⟩, fun j =>
      ⟨add_nonneg (add_nonneg (hu0 j) (hv0 j)) (hw0 j),?_,?_,?_⟩⟩
  · intro h; rw [← vecNorm_matrix]; exact (hp j () h).1.trans (ha' j)
  · intro h i; rw [← vecNorm_array]; exact (hn j i h).1.trans (hb' j)
  · intro h; rw [← vecNorm_matrix]; exact (hp j () h).2.1.trans (ha' j)
  · intro h i; rw [← vecNorm_array]; exact (hn j i h).2.1.trans (hb' j)
  · intro h
    rw [← vecNorm_matrix]
    exact (hp j () h).2.2.trans (by unfold ε; linarith [hv0 j,hw0 j])
  · intro h i
    exact (hw' j i h).2.2.trans (le_add_of_nonneg_left (add_nonneg (hu0 j) (hv0 j)))
  · intro h i
    rw [← vecNorm_array]
    exact (hn j i h).2.2.trans (by unfold ε; linarith [hu0 j,hw0 j])

/-- Full-array bound and perturbation estimate from entrywise input hypotheses. -/
theorem StableSites.products {F F' : (j : ℕ) → Sites (I j) α H r} {D : ℕ → ℕ}
    (hs : StableSites ρ F F') (hρ : IsScale ρ) (hr : 0 < r)
    (hd : Moderate ρ (fun j => (D j : ℝ))) (hf : ∀ j, (F j).Valid)
    (hf' : ∀ j, (F' j).Valid) :
    ∃ c ε : ℕ → ℝ, Moderate ρ c ∧ Small ρ ε ∧
      ∀ j d, d ≤ D j → ∀ e : Fin d → I j,
        arrayNorm ((F j).block e) ≤ c j ∧ arrayNorm ((F j).block e - (F' j).block e) ≤ ε j := by
  obtain ⟨a,u,ha,hu,hb,hb',hc⟩ := hs.envelopes hρ
  obtain ⟨c,hc',he⟩ := uniform_products hρ hr F hd ha hf hb
  obtain ⟨ε,hε,he'⟩ := uniform_products_change hρ hr F F' hd ha hu hf hf' hb hb' hc
  exact ⟨c,ε,hc',hε,fun j d h e => ⟨he j d h e,he' j d h e⟩⟩

end SimApprox.Products
end
end

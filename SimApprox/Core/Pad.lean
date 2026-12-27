module

public import SimApprox.Core.Simultaneous

/-! # Bounded labels for a varying exceptional block

Pad a nonempty finite coordinate type by repeating one of its entries.
The padded readout is a submatrix with repetition. Taking a section of
the padding recovers the original readout, so both rank inequalities
only use monotonicity under row and column selection.
-/

@[expose] public section
noncomputable section
namespace SimApprox
open Matrix

variable {E V I J K U W κ H : Type} {r N : ℕ}

structure Padding (I : Type) (N : ℕ) where
  put : I → Fin N
  get : Fin N → I
  recover : Function.LeftInverse get put

def paddingOfCard [Fintype I] [Nonempty I] (h : Fintype.card I ≤ N) : Padding I N :=
  let e : I ↪ Fin N := Classical.choice
    (Function.Embedding.nonempty_of_card_le (h.trans_eq (Fintype.card_fin N).symm))
  ⟨e,Function.invFun e,Function.leftInverse_invFun e.injective⟩

namespace CoreTuple

def rows (x : CoreTuple κ H E V r) (e : U → E) (p : W → V) : CoreTuple κ H U W r :=
  ⟨x.T,x.lam,x.P,x.C.submatrix e id,x.L.submatrix p id⟩

theorem Valid.rows [Fintype H] [DecidableEq H] {real : Prop} {π : Equiv.Perm H}
    {x : CoreTuple κ H E V r} (h : x.Valid real π) (e : U → E) (p : W → V) :
    (x.rows e p).Valid real π :=
  ⟨h.commute,h.injective,h.primary,fun hr =>
    ⟨(h.base hr).1,fun i => (h.base hr).2.1 (e i),fun i => (h.base hr).2.2 (p i)⟩,h.paired⟩

abbrev Pattern (N : ℕ) :=
  (Fin N → Fin N → Fin N) × (Fin N → Fin N → Fin N)

def pattern (u : Padding E N) (v : Padding V N) (a : Padding I N) (b : Padding J N)
    (e : I → J → E) (p : I → J → V) : Pattern N :=
  (fun i j => u.put (e (a.get i) (b.get j)),fun i j => v.put (p (a.get i) (b.get j)))

def Approx (x : CoreTuple κ H E V r) (e : I → J → E) (p : I → J → V) (δ : ℝ) : Prop :=
  ∃ B : Matrix (I × Word κ (r^2)) (J × Word κ (r^2)) ℂ, B.rank ≤ r ∧
    ∀ i j, ‖wordKernel x.T x.C x.L e p i j - B i j‖ ≤ δ

variable [Finite κ] [Finite J]

theorem pad_approx (x : CoreTuple κ H E V r)
    (u : Padding E N) (v : Padding V N) (a : Padding I N) (b : Padding J N)
    {e : I → J → E} {p : I → J → V} {δ : ℝ} (h : x.Approx e p δ) :
    let q := pattern u v a b e p
    (x.rows u.get v.get).Approx q.1 q.2 δ := by
  obtain ⟨B,hb,herr⟩ := h
  let f := Prod.map a.get (id : Word κ (r^2) → _)
  let g := Prod.map b.get (id : Word κ (r^2) → _)
  refine ⟨B.submatrix f g,(Matrix.rank_submatrix_le B f g).trans hb,?_⟩
  intro i j
  have hrow {U : Type} (M : Matrix U (Fin r) ℂ) (c : Padding U N) (t : U) :
      M.submatrix c.get id (c.put t) = M t := by
    funext k
    simp only [submatrix_apply,c.recover _,id_eq]
  simpa only [rows,wordKernel,pattern,submatrix_apply,of_apply,Prod.map_fst,Prod.map_snd,
    hrow,id_eq,f,g] using herr (f i) (g j)

theorem unpad_rank (x : CoreTuple κ H (Fin N) (Fin N) r)
    (u : Padding E N) (v : Padding V N) (a : Padding I N) (b : Padding J N)
    (e : I → J → E) (p : I → J → V)
    (h : let q := pattern u v a b e p
      (wordKernel x.T x.C x.L q.1 q.2).rank ≤ r) :
    (wordKernel x.T (x.rows u.put v.put).C (x.rows u.put v.put).L e p).rank ≤ r := by
  let q := pattern u v a b e p
  let A := wordKernel x.T x.C x.L q.1 q.2
  let f := Prod.map a.put (id : Word κ (r^2) → _)
  let g := Prod.map b.put (id : Word κ (r^2) → _)
  have he : wordKernel x.T (x.rows u.put v.put).C (x.rows u.put v.put).L e p =
      A.submatrix f g := by
    ext i j
    simp only [A,rows,wordKernel,q,pattern,submatrix_apply,of_apply,Prod.map_fst,Prod.map_snd,
      a.recover _,b.recover _,id_eq,f,g]
    rfl
  exact he.symm ▸ (Matrix.rank_submatrix_le A f g).trans h

end CoreTuple
end SimApprox
end
end

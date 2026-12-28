module

public import Holstein.SeamSide

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

open Period

variable {d L : ℕ} [NeZero L] (v : d ≤ 3) (e : 600 ≤ L)
    {s : Fin 6} {b : Bool} {R : Finset (Sites d L)} (p : Seam.Pick v s b R)

include e p in
theorem lead_size (i : Sites d L) :
    ∃ H : Finset (Sites d L), H.card ≤ 8 ∧ ∀ x, lead v s R x = i → x ∈ H := by
  by_cases t : i ∈ R
  · refine ⟨(grid v L).stars i,((grid v L).degree _).trans (by decide),?_⟩
    intro x a
    rw [lead] at a
    split at a
    · exact a ▸ nearby (grid v L) R x
    have w : Seam.safe s (Seam.rep s x) := a.symm ▸ p.clear _ t
    rw [Seam.fixed e w] at a
    exact a.symm ▸ (grid v L).center i
  refine ⟨Seam.fiber i,Seam.small _,?_⟩
  intro x a
  rw [lead] at a
  split at a
  · next h =>
      rw [boss,dite_eq_left h] at a
      exact (t (a ▸ ((grid v L).halo_mem.mp h).choose_spec.1)).elim
  exact a ▸ Seam.covers s x

def cut (v : d ≤ 3) (e : 600 ≤ L) {s : Fin 6} {b : Bool} {R : Finset (Sites d L)}
    (p : Seam.Pick v s b R) (C : Finset (Sites d L)) : Board (Sites d L) (Roads d L) where
  g := streets d L
  Y := touch (streets d L) C
  side := side s b R
  boss := lead v s R
  bind i _ a := lead_bond v e p i a

omit [NeZero L] in
theorem build_good {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    (M : Board V E) (D U : Finset V)
    (a : Covers M.g) (s : U ⊆ D) (y : M.Y = touch M.g D)
    (center : ∀ i ∈ U, M.side i = false ∧ M.boss i = i)
    (x : ∀ i, (M.g i).1 ∈ U ∨ (M.g i).2 ∈ U → M.side (M.g i).1 = M.side (M.g i).2)
    (inside : ∀ i, ∃ H : Finset V, H.card ≤ 8 ∧ ∀ x, M.boss x = i → x ∈ H)
    (small : ∀ H, (touch M.g H).card ≤ 6*H.card) :
    M.Good U := by
  refine ⟨center,?_,?_,fun l i => M.sizes l inside small i⟩
  · intro i t z
    have n := (mem_filter.mp t).2
    apply n
    apply x i
    unfold Board.port endAt at z
    split at z
    · exact Or.inr z
    exact Or.inl z
  intro i w
  obtain ⟨j,k⟩ := a i
  have q : j ∈ M.Y := by rw [y,mem_touch,k];exact Or.inl (s w)
  exact mem_union_left _ (mem_image.mpr ⟨j,q,by rw [k];exact (center i w).2⟩)

theorem good {C : Finset (Sites d L)} (a : 2 ≤ d) (y : R ⊆ C) :
    (cut v e p C).Good R := by
  apply build_good (cut v e p C) C R (cover L a) y rfl _
    (inside v e p) (lead_size v e p) (touch_size v)
  intro i q
  refine ⟨by simp [cut,side,q],?_⟩
  change lead v s R i = i
  rw [lead,ite_eq_left ((grid v L).extend _ q)]
  exact assign _ _ p.spaced q ((grid v L).center _)

end Shard
end HH

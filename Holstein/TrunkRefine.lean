module

public import Holstein.TrunkOrder

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r s D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable {N N' : Finset (Sites d L) → Prop} {p q : List (Finset (Sites d L))}

theorem Scan.refine (h : Scan b μ N X p Y) (j : C ⊆ X)
    (r : ∀ A ∈ p, rank b μ C ≤ rank b μ A) :
    C ⊆ Y ∨ ∃ A ∈ p, C ⊆ A := by
  induction h with
  | done => exact Or.inl j
  | @next X A Y p u t ih =>
    by_cases e : Disjoint C A
    · have f := ih (fun _ v => mem_sdiff.mpr ⟨j v,disjoint_left.mp e v⟩)
        (fun _ v => r _ (List.mem_cons_of_mem _ v))
      rcases f with k|⟨B,v,w⟩
      · exact Or.inl k
      exact Or.inr ⟨_,List.mem_cons_of_mem _ v,w⟩
    obtain ⟨x,i,g⟩ := not_disjoint_iff.mp e
    refine Or.inr ⟨A,List.mem_cons_self,fun y v => Classical.byContradiction fun w => ?_⟩
    have o := u.is.gap x g y (j v) w
    have p := ((rank_ok b μ C).1 _ i _ v).trans
      ((dim_outer _).trans (outer_mono (r A List.mem_cons_self)))
    omega

theorem First.replace (u : First b μ N X A)
    (e : ∀ C ⊆ X, rank b μ C ≤ rank b μ A → (N C ↔ N' C)) :
    First b μ N' X A := by
  refine ⟨⟨u.sub,u.live,(e A u.sub le_rfl).mp u.good,u.small,u.gap⟩,?_⟩
  intro C g
  by_contra! h
  exact h.not_ge (u.low C ⟨g.sub,g.live,(e _ g.sub h.le).mpr g.good,g.small,g.gap⟩)

theorem First.same (u : First b μ N X A)
    (e : ∀ C ⊆ X, rank b μ C ≤ rank b μ A → (N C ↔ N' C)) :
    First b μ N X = First b μ N' X := by
  have t := u.replace e
  funext B
  apply propext
  constructor
  · exact fun g => g.replace (fun C i j => e C i (j.trans (g.low _ u.toReady)))
  exact fun g => g.replace (fun C i j => (e C i (j.trans (g.low _ t.toReady))).symm)

end Trunk
end HH

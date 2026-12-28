module

public import Holstein.TrunkScan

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

theorem Scan.remainder (h : Scan b μ N X p Y) :
    Y ⊆ X ∧ Tight b μ N Y ∧ (Y.Nonempty → N Y → L ≤ 2*outer (rank b μ Y)+1) := by
  induction h with
  | done e =>
    refine ⟨Subset.refl _,inactive e,fun p g => le_of_not_gt fun j => ?_⟩
    exact e _ ⟨Subset.refl _,p,g,j,fun _ _ _ t k => (k t).elim⟩
  | next _ _ ih => exact ⟨ih.1.trans sdiff_subset,ih.2⟩

theorem Scan.output (h : Scan b μ N X p Y) (e : A ∈ p) :
    A ⊆ X ∧ A.Nonempty ∧ N A ∧ 2*outer (rank b μ A)+1 < L ∧ Tight b μ N A ∧
      isolated (A ∪ Y) A (4*outer (rank b μ A)+1) ∧ Disjoint A Y := by
  induction h with
  | done => simp at e
  | @next X C Y p u r ih =>
    rcases List.mem_cons.mp e with rfl|i
    · have a := u.is
      have y := r.remainder.1
      have j := union_subset a.sub (y.trans sdiff_subset)
      exact ⟨a.sub,a.live,a.good,a.small,a.tight,fun _ i _ t => a.gap _ i _ (j t),
        disjoint_left.mpr fun _ g v => (mem_sdiff.mp (y v)).2 g⟩
    exact ⟨(ih i).1.trans sdiff_subset,(ih i).2⟩

theorem Scan.partition (h : Scan b μ N X p Y) :
    x ∈ X ↔ x ∈ Y ∨ ∃ A ∈ p, x ∈ A := by
  induction h with
  | done => simp
  | @next X A Y p u r ih =>
    have e : (x ∈ X ∧ x ∉ A) ↔ (x ∈ Y ∨ ∃ C ∈ p, x ∈ C) := mem_sdiff.symm.trans ih
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    have t : x ∈ A → x ∈ X := fun e => u.is.sub e
    constructor
    · intro i
      by_cases j : x ∈ A
      · exact Or.inr (Or.inl j)
      exact (e.mp ⟨i,j⟩).imp_right Or.inr
    rintro (i|j|k)
    · exact (e.mpr (Or.inl i)).1
    · exact t j
    exact (e.mpr (Or.inr k)).1

end Trunk
end HH

module

public import Holstein.TrunkFuel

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
variable [NeZero L]

theorem Fuel.fork (e : Fuel b μ X w) (a : Tree X A) (c : Tree X B)
    (t : Disjoint A B) (i : x ∈ A) (j : y ∈ B)
    (h : isolated X A (sep x y)) (g : isolated X B (sep x y)) :
    (∑ z ∈ area X A, w z) + (extra b μ A (sep x y) : ℝ) +
    ((∑ z ∈ area X B, w z) + (extra b μ B (sep x y) : ℝ)) ≤
      ∑ z ∈ area X (A ∪ B), w z := by
  have n : A ≠ X := fun u => disjoint_right.mp t j (u.symm ▸ c.sub j)
  have m : B ≠ X := fun u => disjoint_left.mp t i (u.symm ▸ a.sub i)
  have d := (cell_disjoint a.sub c.sub t).mono h.allocated g.allocated
  have p : sep x y ≤ diam (A ∪ B) :=
    dist_le (mem_union_left _ i) (mem_union_right _ j)
  refine (add_le_add (e.use a n h) (e.use c m g)).trans ?_
  rw [← sum_union d]
  exact sum_le_sum_of_subset_of_nonneg
    (union_subset (h.room subset_union_left p) (g.room subset_union_right p))
    fun x _ _ => e.nn x

theorem fork_price (b : ℕ) (μ : Sites d L → ℕ) (t : Disjoint A B)
    (i : x ∈ A) (j : y ∈ B) :
    4*rank b μ (A ∪ B) + 2*jump (sep x y) ≤ 4*rank b μ A + 4*rank b μ B + 272 +
      extra b μ A (sep x y) + extra b μ B (sep x y) := by
  have h := rank_le (merge_fit (rank_ok b μ _) (rank_ok b μ _) t i j)
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 4 h) _).trans (link_pay _ _ _)

end Trunk
end HH

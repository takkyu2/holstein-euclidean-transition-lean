module

public import Holstein.TrunkCell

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

def ringSet (A : Finset (Sites d L)) (D : ℕ) := halo A D \ halo A (diam A)

def extra (b : ℕ) (μ : Sites d L → ℕ) (A : Finset (Sites d L)) (D : ℕ) :=
  8*(jump D-rank b μ A-1)

structure Fuel (b : ℕ) (μ : Sites d L → ℕ) (X : Finset (Sites d L))
    (w : Sites d L → ℝ) : Prop where
  nn : ∀ x, 0 ≤ w x
  pay : ∀ A ⊆ X, A.Nonempty → A ≠ X → ∀ D, isolated X A D →
    (extra b μ A D : ℝ) ≤ ∑ x ∈ ringSet A D, w x

omit [NeZero L] in
theorem area_disjoint (X A : Finset (Sites d L)) (D : ℕ) :
    Disjoint (area X A) (ringSet A D) :=
  disjoint_left.mpr fun _ a e => (mem_sdiff.mp e).2 (mem_inter.mp a).2

theorem isolated.allocated (h : isolated X A D) :
    area X A ∪ ringSet A D ⊆ Trunk.cell X A :=
  union_subset inter_subset_left (sdiff_subset.trans h.cell)

theorem isolated.room (h : isolated X A D) (f : A ⊆ B) (u : D ≤ diam B) :
    area X A ∪ ringSet A D ⊆ area X B := by
  refine union_subset (areas_in X f) ?_
  exact subset_inter ((sdiff_subset.trans h.cell).trans (cell_in _ f))
    (sdiff_subset.trans (halo_in f u))

omit [NeZero L] in
theorem Fuel.use (e : Fuel b μ X w) (a : Tree X A) (c : A ≠ X)
    (h : isolated X A D) :
    (∑ x ∈ area X A, w x) + (extra b μ A D : ℝ) ≤
      ∑ x ∈ area X A ∪ ringSet A D, w x := by
  rw [sum_union (area_disjoint _ _ _)]
  exact add_le_add_right (e.pay A a.sub a.live c D h) _

end Trunk
end HH

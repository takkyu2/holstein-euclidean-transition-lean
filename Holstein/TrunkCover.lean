module

public import Holstein.TrunkRings
public import Holstein.TrunkExpense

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
variable [NeZero L] {i j : Fin d} {F : Glow.Field d L} {q : Loop.Tile d L ℤ}

theorem Tight.fuel (p : Tight b μ (neutral q) X) (h : 3 ≤ L)
    (t : Loop.encodes F q) (w : Loop.marks q ⊆ X) :
    Fuel b μ X (fun x => 512*energy F x) := by
  have nn (x : Sites d L) : 0 ≤ 512*energy F x :=
    mul_nonneg (by norm_num) (energy_nn F x)
  refine ⟨nn,fun A j e r D a => ?_⟩
  by_cases u : neutral q A
  · have g := jump_le.mpr (p A j e r u _ a)
    simp only [extra,Nat.sub_eq_zero_of_le g,Nat.zero_sub,mul_zero,Nat.cast_zero]
    exact sum_nonneg fun _ _ => nn _
  obtain ⟨z,o⟩ := e
  let n := rank b μ A
  let k := jump D-n-1
  let H := fun i => annulus z (outer (n+i))
  have c (i : ℕ) : diam A ≤ outer (n+i) :=
    ((diam_rank b μ A).trans (dim_outer _)).trans (outer_mono (Nat.le_add_right _ _))
  have y (i : ℕ) (f : i ∈ range k) : n+i+1 < jump D := by
    have v := mem_range.mp f
    unfold k at v
    omega
  have g : (range k).biUnion H ⊆ ringSet A D := by
    intro x m
    obtain ⟨i,f,l⟩ := mem_biUnion.mp m
    exact ring_in o (c i) (y i f) l
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg g fun _ _ _ => nn _)
  rw [sum_biUnion (rings_disjoint z n k)]
  have v : (extra b μ A D : ℝ) = ∑ _i ∈ range k, (8:ℝ) := by
    simp [extra,k,n,mul_comm]
  rw [v]
  exact sum_le_sum fun i f => expense h t w o (c i) a
    (jump_gt.mp (by have := y i f;omega : n+i < jump D)) (outer_pos _) u

theorem Tight.estimate (p : Tight b μ (neutral q) X) (h : 3 ≤ L)
    (t : Loop.encodes F q) (w : Loop.marks q ⊆ X) (i : x ∈ X) :
    (ticket x X : ℝ)+4*rank b μ X ≤ labor b μ X + 2*(X.card:ℝ) + 512*‖F‖^2 := by
  have v := (p.fuel h t w).ticket i
  rw [← mul_sum,energy_total] at v
  exact v

end Trunk
end HH

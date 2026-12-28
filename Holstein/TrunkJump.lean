module

public import Holstein.TrunkRank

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

theorem reach (D : ℕ) : ∃ n, D ≤ 4*outer n := by
  refine ⟨D,?_⟩
  have h : 2^D ≤ outer D := Nat.pow_le_pow_right (by decide) (by omega)
  have t := Nat.lt_two_pow_self (n:=D)
  omega

def jump (D : ℕ) := Nat.find (reach D)

theorem jump_le : jump D ≤ n ↔ D ≤ 4*outer n := by
  refine ⟨fun h => ?_,Nat.find_min' (reach D)⟩
  exact (Nat.find_spec (reach D)).trans (Nat.mul_le_mul_left _ (outer_mono h))

theorem jump_ok (D : ℕ) : D ≤ 4*outer (jump D) := jump_le.mp le_rfl

theorem jump_gt : n < jump D ↔ 4*outer n < D := by
  simp only [← not_le,jump_le]

theorem mass_sub (μ : Sites d L → ℕ) (g : A ⊆ B) : mass μ A ≤ mass μ B :=
  sum_le_sum_of_subset g

theorem mass_join (μ : Sites d L → ℕ) (g : Disjoint A B) :
    mass μ (A ∪ B) = mass μ A + mass μ B := sum_union g

theorem rank_sub (b : ℕ) (μ : Sites d L → ℕ) (g : A ⊆ B) : rank b μ A ≤ rank b μ B := by
  obtain ⟨p,t,w,e⟩ := rank_ok b μ B
  exact rank_le ⟨fun x a y c => p x (g a) y (g c),t,(mass_sub _ g).trans w,e⟩

variable [NeZero L]

theorem rank_single (b : ℕ) (μ : Sites d L → ℕ) (x : Sites d L) :
    rank b μ {x} ≤ 64*(b+μ x+1) := by
  refine rank_le ⟨?_,μ x,?_,le_rfl⟩
  · simp [sep_self]
  simp only [mass,sum_singleton]
  exact Nat.lt_two_pow_self.le

end Trunk
end HH

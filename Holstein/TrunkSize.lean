module

public import Holstein.TrunkAtlas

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

theorem dyad (n : ℕ) (t : n < m) : (∑ r ∈ range (n+1), 2^(m-1-r)) ≤ (2:ℕ)^m := by
  induction n generalizing m with
  | zero =>
    simp only [zero_add,range_one,sum_singleton,tsub_zero]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  | succ n ih =>
    rw [sum_range_succ']
    have e (r : ℕ) : m-1-(r+1) = m-1-1-r := by omega
    rw [show (fun r : ℕ => (2:ℕ)^(m-1-(r+1))) = (fun r => 2^(m-1-1-r)) from
      funext fun r => congrArg (fun a => (2:ℕ)^a) (e r)]
    rw [tsub_zero]
    refine (Nat.add_le_add_right (ih (m:=m-1) (by omega)) _).trans_eq ?_
    rw [← mul_two,← pow_succ];congr;omega

theorem range_size (t : d ≤ 3) (p : State d L) (r : ℕ) :
    (rangeTo p r).card ≤ 2^(3072*r+12) := by
  refine card_image_le.trans ((Loop.cube_card ..).trans ?_)
  have h : 1 ≤ outer r := by unfold outer;exact Nat.one_le_two_pow
  have y : 2*(4*outer r)+1 ≤ 2^(4+1024*r) := by
    rw [pow_add]
    change 2*(4*outer r)+1 ≤ 16*outer r
    omega
  exact (Nat.pow_le_pow_left y d).trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ t).trans (by omega)))

theorem tally (p : Finset (State d L)) (t : d ≤ 3) (r : ℕ) :
    (p.biUnion fun a => rangeTo a r).card ≤ p.card * 2^(3072*r+12) := by
  refine card_biUnion_le.trans ((sum_le_sum (fun a _ => range_size t a r)).trans_eq ?_)
  rw [sum_const,smul_eq_mul]

end Trunk
end HH

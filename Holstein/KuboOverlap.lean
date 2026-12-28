module

public import Holstein.OscThermal
public import Holstein.OscQuadrature
public import Holstein.Rotate01

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Kubo

open Heat Flow Matrix Word
variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}
    {A B : Op (Ion K)} {x y : Site X} {e : Edge X} {b : Bool}

def overlap (b : Bool) (j k : ℕ) := if b then pairW j k else pairW k j

theorem overlap_sum (b : Bool) (j k : ℕ) :
    HasSum (fun n => shift b j n * shift (!b) k n) (overlap b j k) := by
  cases b
  · simpa only [overlap,Bool.false_eq_true,ite_false,Bool.not_false,mul_comm] using pair_sum k j
  exact pair_sum _ _

theorem increment (b : Bool) (j k : ℕ) :
    √(↑(k+1):ℝ) * overlap b j (k+1) =
      2*sign b * overlap b j k + √(j:ℝ)*overlap b (j-1) k := by
  have a := (overlap_sum b j k).mul_left (sign b)
  have g : HasSum (fun n : ℕ => shift b j n * (√(n:ℝ)*shift (!b) k (n-1)))
      (sign b * overlap b j k + √(j:ℝ)*overlap b (j-1) k) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [sum_range_one,Nat.cast_zero,sqrt_zero,zero_mul,mul_zero,sub_zero]
    convert a.add ((overlap_sum b (j-1) k).mul_left (√(j:ℝ))) using 1
    funext n
    rw [Nat.add_sub_cancel,← mul_assoc,mul_comm _ (√_),HH.lower]
    ring
  have t := (overlap_sum b j (k+1)).mul_left (√(↑(k+1):ℝ))
  refine t.unique ?_
  convert a.add g using 1
  · funext n
    rw [mul_left_comm,HH.raise,sign_not]
    ring
  ring

theorem reverse_inc (b : Bool) (j k : ℕ) :
    √(↑(j+1):ℝ) * overlap b (j+1) k =
      -(2*sign b) * overlap b j k + √(k:ℝ)*overlap b j (k-1) := by
  -- Exchange the arguments before instantiating the infinite overlap sum.
  have flip (x y : ℝ) : (if !b then x else y) = if b then y else x := by
    cases b <;> rfl
  have h (m n : ℕ) : overlap (!b) m n = overlap b n m :=
    flip (pairW m n) (pairW n m)
  have e := increment (!b) k j
  rw [h,h,h,sign_not,mul_neg] at e
  exact e

theorem level_diff (b : Bool) (j k : ℕ) :
    ((k:ℝ)-j) * overlap b j k = 2*sign b *
      (√(k:ℝ) * overlap b j (k-1) + √(j:ℝ) * overlap b (j-1) k) := by
  have q : (k:ℝ) * overlap b j k = √(k:ℝ) *
      (2*sign b * overlap b j (k-1) + √(j:ℝ)*overlap b (j-1) (k-1)) := by
    cases k with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one,← increment,← mul_assoc,← sq,sq_sqrt (by positivity)]
  have t : (j:ℝ) * overlap b j k = √(j:ℝ) *
      (-(2*sign b) * overlap b (j-1) k + √(k:ℝ)*overlap b (j-1) (k-1)) := by
    cases j with
    | zero => simp
    | succ j => rw [Nat.succ_sub_one,← reverse_inc,← mul_assoc,← sq,sq_sqrt (by positivity)]
  rw [sub_mul,q,t]
  ring

end Kubo
end HH

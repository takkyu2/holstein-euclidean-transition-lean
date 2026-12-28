module

public import Holstein.WickDelta
public import Holstein.WickTurns

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wick

open Period Gas Shard Glow
variable {d L n : ℕ} [NeZero L] {v : d ≤ 3}
    {C A B Q M : Finset (Sites d L)} {x y z : Sites d L}
    {F D U V : Glow.Field d L} {e : Roads d L} {s h : ℝ}
    {P : Glow.Field d L →+ ℝ}

theorem dilute_half {n : ℕ} (w : 1 ≤ n) : Net.dilute^n ≤ 1/2 :=
  (pow_le_of_le_one Net.dilute_pos.le (by norm_num [Net.dilute]) (by omega)).trans
    (by norm_num [Net.dilute])

omit [NeZero L] in
theorem range_one (C : Finset (Sites d L)) : 1 ≤ rangeCost C := by
  unfold rangeCost;linarith [Nat.cast_nonneg (α:=ℝ) C.card]

omit [NeZero L] in
theorem cost (w : C.Nonempty) :
    2*(12*Net.dilute^C.card) * rangeCost C^2 ≤ 1 := by
  have a : (C.card+1:ℝ) ≤ 2^C.card := by exact_mod_cast (show C.card+1 ≤ 2^C.card from Nat.lt_two_pow_self)
  have d := Net.dilute_pos
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 2) (by positivity : 0 ≤ 2400000000*Net.dilute^C.card)
  have k : ((2:ℝ)^C.card) ^ 2 = 4^C.card := by
    rw [← pow_mul,mul_comm C.card,pow_mul];norm_num
  rw [k,mul_assoc _ _ ((4:ℝ)^C.card),← mul_pow] at b
  have f := pow_le_of_le_one (by positivity : 0 ≤ Net.dilute*4) (by norm_num [Net.dilute])
    (show C.card ≠ 0 from (card_pos.mpr w).ne')
  unfold rangeCost
  have l : 2400000000*(Net.dilute*4) ≤ 1 := by norm_num [Net.dilute]
  linarith only [b,l,f]

end Wick
end HH

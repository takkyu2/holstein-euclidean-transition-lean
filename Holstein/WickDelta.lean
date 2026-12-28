module

public import Holstein.WickWarp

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

variable (a : Good v C)
include a

theorem Good.advance (F : Glow.Field d L) (u : 0 ≤ h) (k : close C D h) (e : Roads d L) :
    |warp C (F+D) e - warp C F e| ≤ rangeCost C*h := by
  have t := range_pos C
  by_cases b : e ∈ incident C
  · rw [warp,warp,ite_eq_left b,ite_eq_left b,map_add,map_add,
      show arc C e F + arc C e D + wrap (residual C e F+residual C e D) -
        (arc C e F + wrap (residual C e F)) = arc C e D +
        (wrap (residual C e F+residual C e D)-wrap (residual C e F)) by ring]
    refine (abs_add_le ..).trans ((add_le_add (a.distance b u k) ((first ..).trans
      (mul_le_mul_of_nonneg_left (a.height b u k) (by norm_num)))).trans ?_)
    unfold rangeCost
    linarith only [u,show 0 ≤ (C.card:ℝ)*h by positivity]
  simp only [warp,ite_eq_right b,sub_zero,abs_zero];positivity

theorem Good.bend (F : Glow.Field d L) (u : 0 ≤ h) (k : close C D h) (e : Roads d L) :
    |warp C (F+D) e + warp C (F-D) e - 2*warp C F e| ≤ (rangeCost C*h)^2 := by
  by_cases b : e ∈ incident C
  · simp only [warp,ite_eq_left b,map_add,map_sub]
    have y := second (residual C e F) (residual C e D)
    have p := sq_le_sq.mpr ((a.height b u k).trans (le_abs_self _))
    have z := mul_le_mul_of_nonneg_left p (show (0:ℝ) ≤ 4000 by norm_num)
    rw [abs_le]
    unfold rangeCost
    constructor <;> linarith only [abs_le.mp y,z,sq_nonneg ((C.card+1:ℝ)*h)]
  simp only [warp,ite_eq_right b,add_zero,mul_zero,sub_zero,abs_zero];positivity

end Wick
end HH

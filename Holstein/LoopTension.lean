module

public import Holstein.LoopLift

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {u v : Chain d L ℤ} {p : Sites d L → ℤ} {q : Tile d L ℤ}
variable {F : Glow.Field d L} {B : ℝ}

theorem line_sum (F : Glow.Field d L) (i j : Fin d) :
    (∑ x : Sites d L, F (x+Period.shift j,i)^2) = ∑ x, F (x,i)^2 :=
  Fintype.sum_equiv (Equiv.addRight (Period.shift j)) _ _ fun _ => rfl

theorem each_line (F : Glow.Field d L) (i j : Fin d) :
    (∑ x, Glow.curl F x i j ^ 2) ≤ 16*‖F‖^2 := by
  have t (i : Fin d) : (∑ x : Sites d L, F (x,i)^2) ≤ ‖F‖^2 := by
    rw [Glow.field_norm]
    exact single_le_sum (f:=fun j => ∑ x : Sites d L, F (x,j)^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  have four (a b c d : ℝ) :
      (a+b-c-d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
    linarith only [sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg (a+b+c+d)]
  refine (sum_le_sum (s:=univ) (fun x _ =>
    four (F (x,i)) (F (x+Period.shift i,j)) (F (x,j)) (F (x+Period.shift j,i)))).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,line_sum,line_sum]
  linarith only [t i,t j]

theorem instant (n : ℤ) : 16*(n.natAbs:ℝ) ≤ (Arc.step n)^2 := by
  have a : (n.natAbs:ℝ) ≤ (n:ℝ)^2 := by
    rw [← Int.cast_natCast,← Int.cast_pow,Int.cast_le]
    exact (show (n.natAbs:ℤ) ≤ n^2 by
      rw [Int.natCast_natAbs];rcases le_total 0 n with h|h
      · rw [abs_of_nonneg h];nlinarith
      rw [abs_of_nonpos h];nlinarith)
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) (show 4 ≤ 2*π by linarith [Arc.circle_size]) 2
  rw [Arc.step,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg (n:ℝ)),a]

end Loop
end HH

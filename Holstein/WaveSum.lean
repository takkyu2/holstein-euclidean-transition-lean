module

public import Holstein.WaveTransfer

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {U V : E → ℝ} {d v w x : E} {a b : ℝ}
variable {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → E → ℝ} {s : ℝ}

def total (F : ι → E → ℝ) (x : E) := ∑ i, exp (-F i x)
def unite (F : ι → E → ℝ) (x : E) := -log (total F x)

omit [Module ℝ E] [AddCommGroup E] in
theorem total_pos (F : ι → E → ℝ) (x) : 0 < total F x :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

omit [Module ℝ E] [AddCommGroup E] in
theorem undo (F : ι → E → ℝ) (x) : exp (-unite F x) = total F x := by
  rw [unite,neg_neg,exp_log (total_pos ..)]

theorem sum_lines (h : ∀ i, Lines (F i)) : Lines (unite F) := by
  intro x v
  exact ((continuous_finsetSum _ fun i _ => (h i x v).neg.rexp).log
    (fun s => (total_pos F (x+s • v)).ne')).neg

theorem cosh_small (s : ℝ) : exp s+exp (-s) ≤ 2*exp (s^2) := by
  by_cases h : |s| ≤ 1
  · linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2,
      (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (show |-s| ≤ 1 by rwa [abs_neg]))).2,
      Real.add_one_le_exp (s^2)]
  have r : |s| ≤ s^2 := by nlinarith [sq_abs s]
  rw [two_mul]
  exact add_le_add (exp_le_exp.mpr ((le_abs_self _).trans r))
    (exp_le_exp.mpr ((neg_le_abs _).trans r))

theorem cosh_sum {x y z : ℝ} (h : (x+y)/2 ≤ z) (g : |(x-y)/2| ≤ s) :
    exp x + exp y ≤ 2 * exp (z+s^2) := by
  have i := mul_le_mul_of_nonneg_left (cosh_small ((x-y)/2)) (exp_pos ((x+y)/2)).le
  rw [mul_add,← exp_add,← exp_add,mul_left_comm,← exp_add,show (x+y)/2+(x-y)/2=x by ring,
    show (x+y)/2+ -((x-y)/2)=y by ring] at i
  refine i.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add h ?_)) (by norm_num))
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) g 2

end Wave
end HH

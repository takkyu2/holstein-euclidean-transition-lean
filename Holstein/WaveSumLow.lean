module

public import Holstein.WaveSum

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {U V : E → ℝ} {d v w x : E} {a b : ℝ}
variable {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → E → ℝ} {s : ℝ}

def Close (F : ι → E → ℝ) (v : E) (s : ℝ) :=
  ∀ i j x, |F i (x+v) - F j (x+v) - (F i x - F j x)| ≤ s

omit [Module ℝ E] [Fintype ι] [Nonempty ι] in
theorem Close.both (h : Close F v s) (i j x) :
    |(-F i (x+v) + -F j (x-v) - (-F j (x+v) + -F i (x-v)))/2| ≤ s := by
  have m := abs_le.mp (h i j x)
  have n := abs_le.mp (h i j (x-v))
  rw [sub_add_cancel] at n
  rw [abs_le];constructor <;> linarith only [m.1,m.2,n.1,n.2]

omit [Module ℝ E] [Fintype ι] [Nonempty ι] in
theorem pair (h : ∀ i, lower (F i) v a) (c : Close F v s) (i j x) :
    exp (-F i (x+v))*exp (-F j (x-v)) + exp (-F j (x+v))*exp (-F i (x-v)) ≤
      2*exp (-a+s^2) * (exp (-F i x)*exp (-F j x)) := by
  have m := h i x
  have n := h j x
  unfold chord at m n
  rw [← exp_add,← exp_add,mul_assoc,← exp_add,← exp_add,
    show -a+s^2+(-F i x+ -F j x) = (-a-F i x-F j x)+s^2 by ring]
  exact cosh_sum (by linarith only [m,n]) (c.both i j x)

omit [Module ℝ E] in
theorem merge_lower (h : ∀ i, lower (F i) v a) (c : Close F v s) :
    lower (unite F) v (a-s^2) := by
  intro x
  have g : 2*(total F (x+v)*total F (x-v)) ≤ 2*exp (-a+s^2)*(total F x * total F x) := by
    rw [two_mul]
    simp only [total,sum_mul_sum]
    conv_lhs => rhs;rw [sum_comm]
    simp only [← sum_add_distrib,mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => pair h c i j x
  rw [mul_assoc 2] at g
  have b := le_of_mul_le_mul_left g (by norm_num)
  simp only [← undo,← exp_add,exp_le_exp] at b
  unfold chord;linarith only [b]

end Wave
end HH

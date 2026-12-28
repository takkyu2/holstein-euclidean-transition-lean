module

public import Holstein.SpreadConnect

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Spread

open Period Z8 Loop
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {n m s : ℕ} {A B : ℝ} {f g h : Sites d L → ℝ} {F G : Glow.Field d L}

theorem parts (F : Glow.Field d L) (f : Sites d L → ℝ) :
    inner ℝ F (Glow.grad f) = ∑ x, Glow.div F x*f x := by
  rw [Glow.field_inner]
  simp only [Glow.div,sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun x (i : Fin d) =>
    (F (x,i) - F (x-Period.shift i,i))*f x)]
  refine sum_congr rfl fun i _ => ?_
  simp only [Glow.grad_eval,mul_sub,sub_mul,sum_sub_distrib]
  rw [Glow.move (fun x => F (x,i)) f]

theorem Move.dual (w : Move z r (point x) (point y) A) (f : Sites d L → ℝ) :
    |f x - f y| ≤ A*‖Glow.grad f‖ := by
  obtain ⟨G,g⟩ := w
  have h : inner ℝ G (Glow.grad f) = f x - f y := by
    rw [parts]
    simp [g.law,point,sub_mul,sum_sub_distrib]
  rw [← h]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right g.bound (norm_nonneg _))

theorem resistance (f : Sites 3 L → ℝ) (x y : Sites 3 L) :
    |f x - f y| ≤ 30*‖Glow.grad f‖ := (three x y).dual f

theorem two (b : 2*2^n < L) {z x y : Sites 2 L} (f : sep x z ≤ 2^n) (g : sep y z ≤ 2^n) :
    Move z (4*2^n) (point x) (point y) (8+4*n) := by
  exact ((toward b f).back.trans (toward b g)).pad le_rfl (by linarith)

end Spread
end HH

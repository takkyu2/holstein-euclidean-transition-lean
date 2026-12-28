module

public import Holstein.GlowAdjoint
public import Holstein.WardRoad

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Glow

open Period Z8
variable {d L R r : ℕ} [NeZero L] {x y z : Sites d L} {i j : Fin d}

abbrev Field (d L : ℕ) := EuclideanSpace ℝ (Roads d L)

def vec (F : Roads d L → ℝ) : Field d L := WithLp.toLp 2 F

def grad (u : Sites d L → ℝ) : Field d L := vec (Ward.diff u)

def pole (x : Sites d L) := grad (fun y => if y = x then 1 else 0)

def div (F : Field d L) (x) :=
  ∑ i : Fin d, (F (x,i)-F (x-Period.shift i,i))

omit [NeZero L] in
theorem vec_eval (F : Roads d L → ℝ) (i) : vec F i = F i := rfl

theorem grad_eval (u : Sites d L → ℝ) (e : Roads d L) :
    grad u e = u e.1 - u (e.1+Period.shift e.2) := rfl

omit [NeZero L] in
theorem field_norm (F : Field d L) :
    ‖F‖^2 = ∑ i : Fin d, ∑ x : Sites d L, F (x,i)^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Real.norm_eq_abs,sq_abs]
  rw [sum_comm]

omit [NeZero L] in
theorem field_inner (F G : Field d L) :
    inner ℝ F G = ∑ i : Fin d, ∑ x : Sites d L, F (x,i)*G (x,i) := by
  simp only [PiLp.inner_apply,Fintype.sum_prod_type,Real.inner_apply]
  rw [sum_comm]

theorem star (F : Field d L) (x : Sites d L) :
    inner ℝ F (pole x) = div F x := by
  rw [field_inner,div]
  refine sum_congr rfl fun i _ => ?_
  simp only [pole,grad_eval,mul_sub,sum_sub_distrib]
  rw [move (fun z => F (z,i)) (fun z => if z=x then 1 else 0)]
  simp

end Glow
end HH

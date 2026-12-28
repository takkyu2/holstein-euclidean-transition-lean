module

public import Holstein.WaveStir

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j o : List E} {A B : E → ℝ≥0∞}

theorem Profile.stir_skew (p : Profile I k (k/16) P U) (g : space l ≤ I)
    (b : basis l) (e : Twin U U) (h : x ∈ I) (w v : E) :
    ((reduce l (drift k 0 w U) (x+v)-reduce l (drift k 0 w U) (x-v))/2)^2 ≤
      75*k*(‖x‖^2+‖w‖^2)*(3*k*‖v‖^2+P v) := by
  have u : 0 < k := by linarith only [p.strong]
  have a := p.valid.firstCost_of.skew (k:=3*k) (by positivity) (p.stir_both g b)
    (e.stir_of _ _) (show duo x w ∈ bothSpace I from h) (duo v 0)
  have t : duo x w + duo v 0 = duo (x+v) w :=
    show duo (x+v) (w+0) = _ by rw [add_zero]
  have y : duo x w - duo v 0 = duo (x-v) w :=
    show duo (x-v) (w-0) = _ by rw [sub_zero]
  rw [t,y,stir_duo,stir_duo,WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2] at a
  change _ ≤ 25*(3*k*(‖x‖^2+‖w‖^2))*(3*k*(‖v‖^2+‖(0:E)‖^2)+P v) at a
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at a
  linarith only [a]

theorem ratio {a b c D R : ℝ} (h : D ≤ a+b-2*c) (r : ((a-b)/2)^2 ≤ R) :
    (1+D/2-R)*(exp (-a)+exp (-b)) ≤ 2*exp (-c) := by
  have u := cosh_sum (show (-a+ -b)/2 ≤ -c-D/2 by linarith only [h])
    (le_refl |(-a- -b)/2|)
  rw [sq_abs] at u
  have j : exp (-a)+exp (-b) ≤ 2*exp (-c-(D/2-R)) :=
    u.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [r])) (by norm_num))
  calc
    _ ≤ exp (D/2-R) * (exp (-a)+exp (-b)) := mul_le_mul_of_nonneg_right
      (by linarith only [add_one_le_exp (D/2-R)]) (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_left j (exp_pos _).le).trans_eq (by
      rw [mul_left_comm,← exp_add,add_sub_cancel])

end Wave
end HH

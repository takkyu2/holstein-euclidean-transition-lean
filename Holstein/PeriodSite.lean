module

public import Holstein.PeriodExact

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d N L : ℕ} [NeZero N] [NeZero L]


theorem site_weight (R : Run) (r : R.D.r = Ratio d R.D.c R.D.x R.D.y R.D.s)
    (a : Color) (u : ℝ) :
    unitW R N (u/slope R.D) a =
      exp (offsetW R N d + fieldBase R.D*u + u * Wall.Model.signal a - d * self R.D a) := by
  have b : 0 < partAt R.D R.m := part_pos ..
  have t := R.D.pos
  have q : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  rw [unitW,value R.D d r,charge_split,offsetW]
  rw [show ∀ x y z c w : ℝ, x+y+z+c-w = x+(y-w)+(z+c) from by intros;ring]
  conv_rhs => rw [exp_add,exp_add,exp_log (by positivity)]
  field_simp

theorem count_both (f : Sites d L → ℝ) :
    ∑ e : Roads d L, (f (streets d L e).1 + f (streets d L e).2)/2 =
      ∑ v, d * f v := by
  have a (i : Fin d) : (∑ v : Sites d L, f (v+shift i)) = ∑ v, f v :=
    Equiv.sum_comp (Equiv.addRight (shift i)) f
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [streets,← sum_div,sum_add_distrib,a,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum]
  ring

def roadW (D : Book ρ₀) (i j : Tri.Spin N) :=
  leading D.c D.x D.y D.s (Tri.gap i j) (Port.face ρ₀ i.1) (Port.face ρ₀ j.1)

def totalW (D : Book ρ₀) (x : Tri.Config d N L) :=
  ∑ e : Roads d L, roadW D (x (streets d L e).1) (x (streets d L e).2)

end Period
end HH

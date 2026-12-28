module

public import Holstein.BoughComplex

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Bough

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard
variable {ρ₀ : Option Bool}
variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) (z : V → Sew.Tag) (q : E → ℂ) {U W : Finset E}

def wall (D : Book ρ₀) := exp (budget D + 3*|Bridge.stiffness D.c D.s|)
def major (D : Book ρ₀) := Shard.background D * wall D ^ 6

theorem wall_one (D : Book ρ₀) : 1 ≤ wall D :=
  one_le_exp_iff.mpr (by linarith only [budget_ge D,abs_nonneg (Bridge.stiffness D.c D.s)])

theorem major_one (D : Book ρ₀) : 1 ≤ major D :=
  one_le_mul_of_one_le_of_one_le (bg_ge _) (one_le_pow₀ (wall_one _))

theorem cos_bound {u : ℂ} (h : |u.im| ≤ 1/2) :
    ‖Complex.cos u - 1‖ ≤ 3 := by
  have e : exp (1/2) ≤ 2 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have a := (exp_le_exp.mpr (abs_le.mp h).2).trans e
  have b := (exp_le_exp.mpr (show -u.im ≤ 1/2 by linarith [(abs_le.mp h).1])).trans e
  refine (norm_sub_le ..).trans ?_
  rw [norm_one,Complex.cos,norm_div]
  refine (add_le_add_left (div_le_div_of_nonneg_right (norm_add_le ..) (norm_nonneg _)) _).trans ?_
  simp [Complex.norm_exp]
  linarith

omit [DecidableEq V] [DecidableEq E] in
theorem toll_strip (D : Book ρ₀) (i : E) (h : |(q i).im| ≤ 1/2) :
    ‖toll g D z q i‖ ≤ wall D := by
  rw [toll,Complex.norm_exp,wall]
  apply exp_le_exp.mpr
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_neg,price]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact ordinary_bound ..
  split
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (cos_bound h) (abs_nonneg _)
  simp only [norm_zero];positivity

end Bough
end HH

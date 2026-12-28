module

public import Holstein.GaugeTrace
public import Holstein.GaugeChange

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Gauge

open Word Matrix Product Heat Flow Macro Transport

variable {I : Type} [Fintype I] [DecidableEq I] {A H U F : Op I} {p : I → ℝ} {a β : ℝ}


theorem amplify [Nonempty I] (s : Hᵀ = H) {g : ℝ}
    (f : ∀ i j, F i j ≠ 0 → p j-p i = g) :
    trace (complexify F * NormedSpace.exp (complexify (dress p ((-β) • H)))) =
      (exp g : ℂ) * ((trace (F * kernel H β) : ℝ) : ℂ) := by
  have d : complexify ((-β) • H) = (-β) • complexify H := by
    ext i j; simp [complexify]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [dress_exp,d,spectral_heat s]
  by_cases e : F i j = 0
  · simp [complexify,e]
  rw [f i j e]
  simp only [complexify,map_apply]
  ring

theorem estimate [Nonempty I] (s : Hᵀ = H) (b : Bnd F 1) {g : ℝ}
    (f : ∀ i j, F i j ≠ 0 → p j-p i = g)
    (h : ∀ v, ev v (dress p ((-β) • H)) ≤ ev v ((-β) • H) + a * mass v) :
    |trace (F * kernel H β) / Macro.part H β| ≤ exp (a-g) := by
  have t := relative s b h
  rw [amplify s f,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (exp_pos _)] at t
  rw [abs_div,abs_of_pos (part_pos ..),exp_sub,div_le_div_iff₀ (part_pos ..) (exp_pos _),mul_comm]
  exact t

end Gauge
end HH

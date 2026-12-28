module

public import Holstein.WardNorm

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Ward

open Word Matrix Product Heat Flow Macro Transport Gauge
open Period Z8
variable {d L : ℕ} [NeZero L] {Q : (Roads d L → ℝ) → ℝ}
    {P : Fin d → ℝ} {f : Sites d L → ℝ} {u M : ℝ}

def polar (P : Fin d → ℝ) (f : Sites d L → ℝ) (i : Roads d L) :=
  P i.2 * f i.1

def Profile (f : Sites d L → ℝ) (u : ℝ) :=
  0 ≤ u ∧ (∀ x, |f x| ≤ 1) ∧ ∀ x y, |f y-f x| ≤ u * sep x y

omit [NeZero L] in
theorem symmetric_entry (a : Form Q) (i j : Roads d L) :
    entry Q i j = entry Q j i := by
  obtain ⟨H,h,s⟩ := a
  rw [on_basis h s,on_basis h s,s]

/- Symmetry turns the first-order error in a scalar modulation
into a quadratic difference. No spatial symmetry is used. -/
omit [NeZero L] in
theorem polar_formula (a : Form Q) (P : Fin d → ℝ) (f : Sites d L → ℝ) :
    Q (polar P f) = ∑ i : Roads d L, P i.2 *
      (f i.1 ^ 2 * (∑ j, P j.2 * entry Q i j) -
        ∑ j, P j.2 * ((f j.1 - f i.1)^2/2) * entry Q i j) := by
  let h (i j : Roads d L) := P i.2 * P j.2 * f i.1 ^ 2 * entry Q i j / 2
  have z : (∑ i, ∑ j, h i j) - ∑ i, ∑ j, h j i = 0 := sub_eq_zero.mpr sum_comm
  rw [quadratic _ a]
  conv_lhs => rw [← add_zero (∑ _, _),← z]
  simp only [Finset.mul_sum,mul_sub,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold polar h
  rw [symmetric_entry a j i]
  ring

omit [NeZero L] in
theorem moment_two (p : Profile f u) (x y : Sites d L) :
    (f y - f x)^2/2 * exp (-(sep x y:ℝ)/4) ≤ 4*u^2 * radiusCost (sep x y) := by
  let r : ℝ := sep x y
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have g : r ≤ 8 * exp (r/8) := by linarith only [add_one_le_exp (r/8)]
  have e := pow_le_pow_left₀ (abs_nonneg _) (p.2.2 x y) 2
  rw [sq_abs] at e
  calc
    _ ≤ (u*r)^2 / 2 * exp (-r/4) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right e (by norm_num)) (exp_pos _).le
    _ = (u^2 * r * exp (-r/4) / 2) * r := by ring
    _ ≤ (u^2 * r * exp (-r/4) / 2) * (8 * exp (r/8)) :=
      mul_le_mul_of_nonneg_left g (by positivity)
    _ = 4*u^2 * (r * exp (-r/8)) := by
      rw [show -r/8 = -r/4 + r/8 by ring,exp_add]
      ring

end Ward
end HH

module

public import Holstein.KeelRich

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {d N L b : ℕ} [NeZero L] [NeZero N]
    {j : d ≤ 3} {v p τ : ℝ} {S : Trial ρ₀}
    {a : Sites d L → Color} {D F : Glow.Field d L} {x y : Sites d L}
    {O : Glow.Field d L → ℝ≥0∞} {Q X : Finset (Sites d L)}
variable [NeZero S.m]
variable {P : Wall.Dist (Tri.Config d N L)}
open scoped Classical
variable (h : Rich j N L b τ p S v P)

theorem arithmetic (t : ℝ≥0∞) :
    ENNReal.ofReal (1/10)*t + 2 * (ENNReal.ofReal (1/100)*t+ENNReal.ofReal (1/100)*t) ≤
      ENNReal.ofReal (1/2)*t := by
  rw [← add_mul,← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ bot_le
  rw [← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/100)
    (by norm_num),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

include h in
theorem Rich.dipole (r : Grove.reads x y F) (l : ‖F‖ ≤ 30) :
    (∑ t : Tri.Config d N L, defect x y t * point S v 0 t) ≤ 1/2*Period.Z S d L v := by
  have q := h.law.angle r l
  have z : 0 ≤ Period.Z S d L v := (Macro.part_pos _ _).le
  rw [h.gap r] at q
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : (0:ℝ) ≤ 1/2*Period.Z S d L v)).mp
  rw [ENNReal.ofReal_mul (by norm_num),← h.volume h.weight_eq]
  refine q.trans (le_trans ?_ (arithmetic _))
  exact add_le_add (mul_le_mul_of_nonneg_right (blur_bound h.heat.cool) bot_le)
    (mul_le_mul_of_nonneg_left (add_le_add (h.bound x) (h.bound y)) bot_le)

end Keel
end HH

module

public import Holstein.MaskAverage
public import Holstein.ChargeLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d m L K : ℕ} {w : ℝ}
open Color



def ink : Color → ℝ
  | cp => 1
  | cm => -1
  | sc => 0

def margin (w : ℝ) (p : Cell.Spin) (g : Color → ℝ) :=
  ∑ a, linearMask w a p * g a

theorem three (g : Color → ℝ) : ∑ a, g a = g cp + g cm + g sc := by
  change ∑ a ∈ ({cp,cm,sc} : Finset Color), g a = _
  simp [add_assoc]

theorem margin_one (p : Cell.Spin) : margin w p (fun _ => 1) = 1 := by
  rw [margin,three]
  simpa only [mul_one] using linear_sum w p

theorem ink_moment (p : Cell.Spin) : margin w p ink = sectionZ w p := by
  rw [margin,three]
  simp only [ink,linearMask,selector]
  ring

theorem second_moment (p : Cell.Spin) :
    margin w p (fun a => 2*ink a^2-1) ≤ (sectionZ w p)^2 := by
  rw [margin,three]
  simp only [ink,linearMask,selector]
  generalize sectionZ w p = z
  nlinarith [le_abs_self (1-|z|),sq_nonneg (1-|z|),sq_abs z]

theorem read_ink [NeZero m] (h : 3/4 ≤ w) (x : Basis (Fin m) K) :
    w * sectionZ w (readZ (number x)) = stagger x := by
  have q : 0 < w := by linarith
  have z := abs_le.mp (stagger_box x)
  change w * min 2 (max (-2) (stagger x/w)) = _
  rw [max_eq_right ((le_div_iff₀ q).mpr (by linarith)),
    min_eq_right ((div_le_iff₀ q).mpr (by linarith)),mul_div_cancel₀ _ q.ne']

end Period
end HH

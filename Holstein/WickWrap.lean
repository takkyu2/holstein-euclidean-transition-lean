module

public import Holstein.WickCurve

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wick

variable {x y z t s h : ℝ}

open Sprig

def wrap (x : ℝ) := curve (trim x)

theorem match_curve (a : |x| ≤ 5*π/4) (b : |y| ≤ π) (n : ℤ)
    (d : x = y + n • (2*π)) : curve x = curve y := by
  rw [zsmul_eq_mul] at d
  have m : -2 < n ∧ n < 2 := by
    have s : (-2:ℝ) < (n:ℝ) ∧ (n:ℝ) < 2 := by
      constructor <;> apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 2*π) <;>
        linarith only [abs_le.mp a,abs_le.mp b,d,pi_pos]
    exact_mod_cast s
  rcases (show n = -1 ∨ n = 0 ∨ n = 1 by omega) with f|f|f <;> subst n <;> norm_num at d
  · rw [left (by linarith only [abs_le.mp b,d,pi_pos]),right (by linarith only [abs_le.mp a,d])]
    linarith only [d]
  · rw [d]
  rw [right (by linarith only [abs_le.mp b,d,pi_pos]),left (by linarith only [abs_le.mp a,d])]
  linarith only [d]

theorem home (a : |x| ≤ 5*π/4) : wrap x = curve x := by
  exact (match_curve a (trim_le x) (turns x) (by rw [trim,sub_add_cancel])).symm

theorem return_small (a : |x| ≤ 1/2) : wrap x = x := by
  rw [home (by linarith [two_le_pi]),middle (by linarith [two_le_pi])]

theorem periodic (x : ℝ) (n : ℤ) : wrap (x + n • (2*π)) = wrap x := by
  apply match_curve ((trim_le _).trans (by linarith [pi_pos])) (trim_le x)
    (turns x + n - turns (x + n • (2*π)))
  rw [trim,trim,sub_smul,add_smul];abel

theorem inverted (x : ℝ) : wrap (-x) = -wrap x := by
  have u : curve (-trim x) = curve (trim (-x)) := by
    apply match_curve (by rw [abs_neg];linarith [trim_le x,pi_pos]) (trim_le _)
      (turns x + turns (-x))
    rw [trim,trim,add_smul];abel
  rw [wrap,← u,odd,wrap]

end Wick
end HH

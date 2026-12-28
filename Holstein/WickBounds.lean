module

public import Holstein.WickLocal
public import Holstein.WickWrap

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wick

variable {x y z t s h : ℝ}

open Sprig

theorem small (x : ℝ) : |wrap x| ≤ 164 := by
  have h := (trim_le x).trans pi_le_four
  have u := curve_first (h.trans (by norm_num)) (by norm_num : |(0:ℝ)| ≤ 5)
  rw [middle (x:=0) (by rw [abs_zero];positivity),sub_zero,sub_zero] at u
  exact u.trans (by linarith)

theorem local_eq (x : ℝ) (g : |h| ≤ 1/2) : wrap (x+h) = curve (trim x+h) := by
  have u : |trim x + h| ≤ 5*π/4 := (abs_add_le ..).trans (by linarith [trim_le x,two_le_pi])
  rw [← home u,← periodic (trim x+h) (turns x)]
  unfold trim;congr 1;abel

theorem first (x h : ℝ) : |wrap (x+h)-wrap x| ≤ 1000*|h| := by
  by_cases v : |h| ≤ 1/2
  · rw [local_eq _ v,wrap]
    refine (curve_first ((abs_add_le ..).trans (by linarith [trim_le x,pi_le_four]))
      (by linarith [trim_le x,pi_le_four])).trans ?_
    rw [add_sub_cancel_left]
    linarith [abs_nonneg h]
  exact (abs_sub _ _).trans (by linarith only [small (x+h),small x,v])

theorem second (x h : ℝ) :
    |wrap (x+h)+wrap (x-h)-2*wrap x| ≤ 4000*h^2 := by
  by_cases v : |h| ≤ 1/2
  · rw [sub_eq_add_neg x h,local_eq _ v,local_eq _ (by rwa [abs_neg] : |-h| ≤ 1/2),wrap,
      ← sub_eq_add_neg]
    exact (curve_second ..).trans (by linarith [sq_nonneg h])
  have t : 1/4 ≤ h^2 := by nlinarith [sq_abs h]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (small (x+h)),abs_le.mp (small (x-h)),abs_le.mp (small x),t]

end Wick
end HH

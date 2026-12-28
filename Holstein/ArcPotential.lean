module

public import Holstein.ArcRadial

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

def α : ℝ := 1001/1000
def cost (x : ℝ) := 1-cos x
def tilt (x : ℝ) := x-sin x/α
def rate (x : ℝ) := 1-cos x/α
def rest (x : ℝ) := cost x - sin x^2/(2*α)
def excess (x y : ℝ) := cost (x+y)-cost x - y*sin (x+y)
def prime (x y : ℝ) := sin (x+y)-sin x - y*cos (x+y)
def gap (x y : ℝ) := excess x y + α/2*y^2

theorem alpha : 0 < α := by norm_num [α]

theorem tangent (x y : ℝ) :
    rest (x+y) + α/2 * (x-tilt (x+y))^2 = cost x + gap x y := by
  unfold gap excess rest tilt α;ring

theorem rest_floor (x : ℝ) : cost x / 1001 ≤ rest x := by
  unfold rest cost α
  norm_num; linarith only [sin_sq_add_cos_sq x,sq_nonneg (1-cos x)]

theorem tilt_der (x : ℝ) : HasDerivAt tilt (rate x) x :=
  (hasDerivAt_id' x).sub ((Real.hasDerivAt_sin x).div_const _)

theorem rest_der (x : ℝ) : HasDerivAt rest (sin x*rate x) x := by
  convert ((Real.hasDerivAt_cos x).const_sub 1).sub
    (((Real.hasDerivAt_sin x).pow 2).div_const (2*α)) using 1
  · rfl
  norm_num [rate];ring

theorem rate_bound (x : ℝ) : 1/2000 ≤ rate x ∧ rate x ≤ 2 := by
  unfold rate α
  constructor <;> linarith [abs_le.mp (abs_cos_le_one x) |>.1,abs_le.mp (abs_cos_le_one x) |>.2]

end Arc
end HH

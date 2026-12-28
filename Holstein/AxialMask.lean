module

public import Holstein.ColorCov

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Word Matrix Heat Flow Macro Transport EndTrace Moment Color

def clipZ (w z : ℝ) := min 2 (max (-2) (z/w))
def sectionZ (w : ℝ) (p : Cell.Spin) := clipZ w ((p.1-p.2)/2)
def selector (z : ℝ) : Color → ℝ
  | cp => (1-abs (1 - |z|)+z)/2
  | cm => (1-abs (1 - |z|)-z)/2
  | sc => abs (1 - |z|)
def linearMask (w : ℝ) (a : Color) (p : Cell.Spin) := selector (sectionZ w p) a

theorem selector_bounds {z : ℝ} (h : |z| ≤ 2) (a : Color) : |selector z a| ≤ 1 := by
  have b := abs_nonneg z
  have i := le_abs_self z
  have j := neg_le_abs z
  have u : abs (1 - |z|) ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have t := neg_le_abs (1-|z|)
  cases a <;> rw [selector,abs_le] <;> constructor <;> linarith [abs_nonneg (1-|z|)]

theorem linear_bound (w : ℝ) (a : Color) (p : Cell.Spin) : |linearMask w a p| ≤ 1 := by
  apply selector_bounds
  exact abs_le.mpr ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩

theorem linear_ok (w : ℝ) (a : Color) : Masked (linearMask w a) :=
  fun _ _ => linear_bound w a _

theorem linear_cont (w : ℝ) (a : Color) : Continuous (linearMask w a) := by
  cases a <;> unfold linearMask selector sectionZ clipZ <;> fun_prop

theorem linear_sum (w : ℝ) (p : Cell.Spin) :
    linearMask w cp p + linearMask w cm p + linearMask w sc p = 1 := by
  unfold linearMask selector
  ring

theorem linear_test {x y : ℝ} (s : Cell.Spin) (v : 3/4 ≤ wc x y) (a b : Color) :
    chargeRead (linearMask (wc x y) a) (tip x y s b) = if a = b then 1 else 0 := by
  have q : (x-y)/2 ≠ 0 := by unfold wc at v; linarith
  have d : (y-x)/2 = -((x-y)/2) := by ring
  cases a <;> cases b <;> norm_num [chargeRead,linearMask,sectionZ,clipZ,selector,
    tip,poleP,poleM,Cell.pole,plane,wc,d,neg_div,div_self q]

end Phase
end HH

module

public import Holstein.SpinRead

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


def ramp (x : ℝ) := min 1 (max 0 (4*x - 2))
def bias (p : Point) := (p.1.1 - p.2.1) / 2
def zsum (p : Point) := p.1.1 + p.2.1
def pos (p : Point) := ramp (bias p)
def neg (p : Point) := pos p.swap
def super (p : Point) := 1 - pos p - neg p
def poleP (x y : ℝ) : Point := (Cell.pole x, Cell.pole y)
def poleM (x y : ℝ) : Point := (Cell.pole y, Cell.pole x)
def plane (s : Cell.Spin) : Point := (s,s)
def wp (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) := observe X c h pos
def wm (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) := observe X c h neg
def ws (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) := observe X c h super

theorem pos_cont : Continuous pos := by unfold pos ramp bias; fun_prop
theorem neg_cont : Continuous neg := pos_cont.comp continuous_swap
theorem super_cont : Continuous super := (continuous_const.sub pos_cont).sub neg_cont

theorem endpoints {x y : ℝ} (g : 3/4 ≤ (x-y)/2) :
    pos (poleP x y) = 1 ∧ neg (poleP x y) = 0 ∧ super (poleP x y) = 0 ∧
    pos (poleM x y) = 0 ∧ neg (poleM x y) = 1 ∧ super (poleM x y) = 0 := by
  have a : pos (poleP x y) = 1 :=
    min_eq_left (le_trans (by linarith : 1 ≤ 4*((x-y)/2)-2) (le_max_right _ _))
  have b : pos (poleM x y) = 0 := by
    change min 1 (max 0 (4*((y-x)/2)-2)) = 0
    rw [max_eq_left (by linarith),min_eq_right zero_le_one]
  have u : neg (poleP x y) = 0 := b
  have v : neg (poleM x y) = 1 := a
  simp [super,u,v,a,b]

theorem plane_color (s : Cell.Spin) :
    pos (plane s) = 0 ∧ neg (plane s) = 0 ∧ super (plane s) = 1 := by
  norm_num [super,neg,pos,ramp,bias,plane]

theorem exact_ws (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) :
    ws X c h = reading X c h (readOp X (fun p => 1 - ramp ((p.1-p.2)/2) -
      ramp ((p.2-p.1)/2))) := by rw [diag_trace];rfl

theorem exact_wp (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) :
    wp X c h = reading X c h (readOp X (fun p => ramp ((p.1-p.2)/2))) := by
  rw [diag_trace];rfl

theorem exact_wm (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) :
    wm X c h = reading X c h (readOp X (fun p => ramp ((p.2-p.1)/2))) := by
  rw [diag_trace];rfl

theorem balanced (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) :
    wm X c h = wp X c h := observe_sw X c h pos

theorem total_color (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) :
    ws X c h = 1 - 2 * wp X c h := by
  have a : ws X c h = 1 - wp X c h - wm X c h := by
    unfold ws super wp wm
    rw [observe_sub _ _ _ (fun p => 1 - pos p) neg,observe_sub _ _ _ (fun _ => 1) pos,
      observe_const]
  rw [a,balanced];ring

end Macro
end HH

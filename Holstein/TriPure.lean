module

public import Holstein.LiftSlab
public import Holstein.AsympPrice

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}

variable {N d : ℕ} [NeZero N] (p : Meeting c H x y s)

def limiting (d N : ℕ) (u : ℝ) :=
  upperHull (fun n => (pureCell p u d N (n+3)).pressure)
    (fun n => (160*c+4)*d/(↑(n+3:ℕ):ℝ))

theorem pure_limit (hc : 1000000 ≤ c) (v : d ≤ 3) (u : ℝ) (b : u ∈ zone (32*c)) :
    Tendsto (fun n : ℕ => (pureCell p u d N (n+3)).pressure) atTop (𝓝 (limiting p d N u)) := by
  apply hull_limit
  · intro n
    have g := p.cpos
    positivity
  · exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
  · refine ⟨log (size (Spin N)) + 4*(1+rangeField (32*c)),fun n => ?_⟩
    have e := cubic p hc v (empty c d N (n+3))
    exact (pureCell p u d N (n+3)).free_bound (e.localBound _ b)
      (((pureCell p u d N (n+3)).axis_count rfl).trans v)
  · exact fun i j e => slab p u (by omega) (by omega) b

theorem pure_corner (hc : 1000000 ≤ c) (w : 2 ≤ d) (v : d ≤ 3) (N : ℕ) [NeZero N] :
    ∃ y ∈ Wall.Model.middle (32*c), Ridge (limiting p d N) (32*c) y (tolerance c + tolerance c) 0 := by
  refine Cubic.limit w v (fun n u => pureCell p u d N (n+3))
    (fun n => cubic p hc v (empty c d N (n+3))) (fun _ => 0) ?_
  exact fun u b => by simpa only [add_zero] using pure_limit (N:=N) p hc v u b

end Tri
end HH

module

public import Holstein.ArcPressure
public import Holstein.ReturnGap

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}
variable {d b n L : ℕ} [NeZero L] [NeZero b] [NeZero n]
variable {E : Correction d (b*n) L} {u v r : ℝ}
variable (p : Meeting c H x y s)


open scoped Classical

theorem return_mean (m : 2 ≤ d) (m' : d ≤ 3) (hc : 1000000 ≤ c)
    (a : Small c E) (g : u ∈ zone (32*c)) (h : v ∈ zone (32*c))
    (t : Favor p E u v) (w : u < v) {j : Z8.Box d L} (e : j ∈ axes d L) :
    (law p E v).avg (ensemble p E v).siteReturn +
        stiffness c s*(1-(law p E v).avg (fun z => cos (gap (z 0) (z j)))) ≤
      v+1+(|v|+2*stiffness c s)*(6*tolerance c) := by
  let q := law p E v
  have k := local_excess p m m' hc a g h t w.ne' 0
  simp only [opposite,gt_iff_lt,ite_eq_left (sub_pos.mpr w)] at k
  have f : 0 < stiffness c s := by linarith [p.cpos,(local_costs p).1]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left k (by positivity)))
  have y := q.le (fun z _ => paid_edge p a h e z)
  rw [q.add,q.scale,q.sub,q.const,q.add,q.const,q.scale] at y
  rw [Dist.prob]
  convert y using 4
  funext z
  split_ifs <;> rfl

theorem align_price (m : 2 ≤ d) (m' : d ≤ 3) (hc : 1000000 ≤ c)
    (a : Small c E) (g : u ∈ zone (32*c)) (h : v ∈ zone (32*c))
    (t : Favor p E u v) (w : u < v) {j : Z8.Box d L} (e : j ∈ axes d L)
    (f : Tight b r) (r₀ : 0 ≤ r) :
    stiffness c s*(1-(law p E v).avg (fun z => cos (gap (z 0) (z j)))) ≤
      log (6*(b:ℝ))+2 + 3*stiffness c s*r+(|v|+2*stiffness c s)*(6*tolerance c) := by
  have z := return_upper p E v
  rw [arc_ratio] at z
  linarith only [z,trial_price p a h m' f r₀,return_mean p m m' hc a g h t w e]

end Tri
end HH

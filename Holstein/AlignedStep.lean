module

public import Holstein.ReturnAlignment
public import Holstein.AngularBudget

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


theorem aligned (m : 2 ≤ d) (m' : d ≤ 3) {η : ℝ} (e : 0 < η)
    (j : Adequate b η c) (f : Tight b (η/6)) (a : Small c E)
    (g : u ∈ zone (32*c)) (h : v ∈ zone (32*c)) (t : Favor p E u v) (w : u < v)
    (i : Z8.Box d L) (k : Fin d) :
    1 - η ≤ (law p E v).avg (fun z => cos (gap (z i) (z (i+Z8.delta k true)))) := by
  have z := align_price p m m' j.1 a g h t w (show (Z8.delta k true : Z8.Box d L) ∈
    axes d L from mem_image.mpr ⟨k,mem_univ k,rfl⟩) f (by positivity)
  have l := stationarity p E v i (fun z => cos (gap (z 0) (z (Z8.delta k true))))
  simp only [shiftSite,add_zero] at l
  rw [l]
  have r := (local_costs p).1
  apply le_of_mul_le_mul_left _ (show 0 < stiffness c s by linarith [p.cpos])
  linarith only [z,tail_charge p j.1 h,j.2,mul_le_mul_of_nonneg_right r.le
    (show 0 ≤ η/2 by positivity)]

end Tri
end HH

module

public import Holstein.ReturnUpper

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}
variable {d N L : ℕ} [NeZero L] [NeZero N]
variable {E : Correction d N L} {u v : ℝ}
variable (p : Meeting c H x y s)


open scoped Classical

omit [NeZero N] in
theorem paid_edge (a : Small c E) (h : v ∈ zone (32*c)) {j : Z8.Box d L}
    (g : j ∈ axes d L) (z : Config d N L) :
    (ensemble p E v).siteReturn z + stiffness c s * (1 - cos (gap (z 0) (z j))) ≤
      v+1+(|v|+2*stiffness c s)*(if (z 0).1 ≠ .sc then 1 else 0) := by
  let M := ensemble p E v
  let B := ∑ i ∈ M.dirs, M.cost (z 0) (z i)
  have t : M.cost (z 0) (z j) ≤ B :=
    single_le_sum (f:=fun i => M.cost (z 0) (z i)) (fun _ _ => M.nonneg ..) g
  have r := (abs_le.mp (a.norm v h z)).2
  have i : 0 ≤ stiffness c s := by linarith [p.cpos,(local_costs p).1]
  have q := mul_le_mul_of_nonneg_left (neg_one_le_cos (gap (z 0) (z j))) i
  change v*signal (z 0).1 + E v z - B + _ ≤ _
  by_cases e : (z 0).1 = .sc
  · have w := (local_costs p).2 (gap (z 0) (z j)) (z 0).1 (z j).1
    change penalty c x y s (gap (z 0) (z j)) (z 0).1 (z j).1 ≤ B at t
    simp [signal,e] at w t ⊢
    split_ifs at w <;> linarith
  have y : 0 ≤ B := (M.nonneg ..).trans t
  simp only [signal,ite_eq_right e,ite_eq_left e,mul_zero,mul_one]
  linarith only [y,q,r,neg_le_abs v]

end Tri
end HH

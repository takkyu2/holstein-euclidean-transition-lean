module

public import Holstein.TriMargin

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

def Favor (p : Meeting c H x y s) (E : Correction d N L) (u v : ℝ) :=
  max (v-u) 0 - 4*tolerance c*|v-u| <
    (ensemble p E v).pressure - (ensemble p E u).pressure

theorem total_excess (a : Small c E) (g : u ∈ zone (32*c)) (h : v ∈ zone (32*c))
    (b : Favor p E u v) (e : v ≠ u) :
    (law p E v).avg (excess (v-u)) ≤ size (Z8.Box d L) * (5*tolerance c) := by
  let M := ensemble p E v
  let R := ensemble p E u
  let q := law p E v
  have i : M.payoff univ q = size (Z8.Box d L) * M.pressure := by
    rw [Wall.Model.pressure,mul_div_cancel₀ _ (size_pos _).ne',payoff,info]
    simp only [q,law,M,cyl_full,boltz_exact]
  have l := sub_le_sub i.ge (R.full_trial q)
  have k : M.payoff univ q - R.payoff univ q + |v-u| * q.avg (excess (v-u)) ≤
      size (Z8.Box d L) * (max (v-u) 0 + tolerance c*|v-u|) := by
    rw [payoff,payoff,add_sub_add_left_eq_sub,← q.sub,← q.scale,← q.add]
    exact q.bound (fun _ _ => excess_cost p a g h _)
  have w : max (v-u) 0 - 4*tolerance c*|v-u| < M.pressure - R.pressure := b
  change q.avg _ ≤ _
  apply le_of_mul_le_mul_left _ (abs_pos.mpr (sub_ne_zero.mpr e))
  linarith only [mul_lt_mul_of_pos_left w (size_pos (Z8.Box d L)),l,k]

end Tri
end HH

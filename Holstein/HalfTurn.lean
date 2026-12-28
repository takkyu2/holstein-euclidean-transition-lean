module

public import Holstein.Perturbed

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}
variable {d N L : ℕ} [NeZero L]
variable {E : Correction d N L} {u v : ℝ}
variable (p : Meeting c H x y s)

theorem edge_mean (i j : Spin N) (a : Color) :
    (ensemble p E u).cost i j + (ensemble p E u).cost (turn N i) j ≤
      2 * (quarter (stiffness c s) a +
        32*c*((ensemble p E u).miss a i + (ensemble p E u).miss a j)) := by
  have h := cost_limit p (gap i j) i.1 j.1
  have k := cost_limit p (gap (turn N i) j) i.1 j.1
  have l : 0 ≤ quarter (stiffness c s) a := by
    unfold quarter
    split
    · exact le_trans (by linarith [p.cpos]) (local_costs p).1.le
    · exact le_rfl
  change penalty _ _ _ _ _ i.1 j.1 + penalty _ _ _ _ _ i.1 j.1 ≤
    2*(quarter _ _ + 32*c*((if i.1 ≠ a then 1 else 0)+(if j.1 ≠ a then 1 else 0)))
  split_ifs with b t w
  · linarith [p.cpos]
  · linarith
  · linarith
  · rw [not_ne_iff.mp b,not_ne_iff.mp w]
    cases a <;> simp [penalty,selfEnergy,leading,quarter,half_angle]
    linarith

theorem edge_turn (i j : Spin N) :
    (ensemble p E u).cost (turn N i) (turn N j) = (ensemble p E u).cost i j := by
  change penalty _ _ _ _ _ i.1 j.1 = penalty _ _ _ _ _ i.1 j.1
  simp only [penalty,leading,both_angles]

theorem edge_flip (i j : Spin N) :
    (ensemble p E u).cost (flip N i) (flip N j) = (ensemble p E u).cost i j := by
  change penalty c x y s (gap i j) (swap i.1) (swap j.1) = penalty c x y s (gap i j) i.1 j.1
  cases i.1 <;> cases j.1 <;> simp [swap,penalty,selfEnergy,leading]

end Tri
end HH

module

public import Holstein.TriSlope

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}

theorem leading_jump (p : Meeting c H x y s) (hc : 1000000 ≤ c)
    {d : ℕ} (w : 2 ≤ d) (v : d ≤ 3) (N : ℕ) [NeZero N] :
    ∃ y ∈ Wall.Model.middle (32*c), ∃ a b,
      HasDerivWithinAt (limiting p d N) a (Set.Iio y) y ∧
      HasDerivWithinAt (limiting p d N) b (Set.Ioi y) y ∧
      |a| ≤ 2*tolerance c ∧ |b-1| ≤ 2*tolerance c ∧ 999/1000 ≤ b-a := by
  obtain ⟨u,j,g⟩ := pure_corner p hc w v N
  have e : 0 ≤ 32*c := by linarith
  have i := mem_interior_iff_mem_nhds.mpr (zone_inside e j)
  have h := convex_price (N:=N) p hc v
  have a := h.hasDerivWithinAt_leftDeriv_of_mem_interior i
  have b := h.hasDerivWithinAt_rightDeriv_of_mem_interior i
  have f := abs_le.mp (g.left e j a)
  have l := abs_le.mp (g.right e j b)
  rw [← two_mul] at g
  exact ⟨u,j,_,_,a,b,g.left e j a,g.right e j b,by linarith only [l.1,f.2,(allowed hc).2]⟩

end Tri
end HH

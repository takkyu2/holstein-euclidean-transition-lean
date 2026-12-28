module

public import Holstein.OppositeCost
public import Holstein.OppositeJoint
public import Holstein.OppositeGas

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
open Gas Web
variable {w : ℝ} {b : d ≤ 3} {A : Finset (Z8.Box d L)} {o i j : Z8.Box d L}
    {z : Config d N L} {φ : Z8.Box d L → Bool}
variable {W : Activities d N L}

omit [NeZero N] in
theorem plain_same (v : ℝ)
    (g : Web.ConstantOn (grid b L).stars (troubled w z ∪ A) φ) :
    plain p v (repaint w φ z) = plain p v z := by
  let E₀ : Correction d N L := fun _ _ => 0
  let M := ensemble p E₀ v
  have l (i) : M.site (shiftSite i (repaint w φ z)) = M.site (shiftSite i z) := by
    simp only [M,ensemble,E₀,shiftSite,add_zero,repaint]
    split
    · rw [mirror_signal]
    rfl
  have r (e) (a : e ∈ M.links) :
      M.expense (repaint w φ z) e = M.expense z e :=
    repaint_cost p E₀ v g _ _ (mem_product.mp a).2
  change M.energy _ _ = M.energy _ _
  rw [Wall.Model.energy,Wall.Model.energy,full_inner,bodies,bodies,
    sum_congr (s₁:=univ) rfl (fun i _ => l i),sum_congr rfl r]

theorem invariant (D : Rich c b W) (h : v ∈ zone (32*c))
    (g : Web.ConstantOn (grid b L).stars (troubled w z ∪ A) φ) :
    (add_marks p D h).w (repaint w φ z,A) = (add_marks p D h).w (z,A) := by
  rw [mark_formula,mark_formula,plain_same p v g]
  unfold Net.ticket Net.partition
  refine congrArg (_ * ·) (congrArg (_ * ·) (sum_congr rfl fun C r => ?_))
  rw [Net.inflate,Net.inflate,partial_mirror D.toDiagram h g C (mem_powerset.mp r)]

end Tri
end HH

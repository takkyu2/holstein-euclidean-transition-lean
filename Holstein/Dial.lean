module

public import Holstein.CostLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {N : ℕ}

abbrev Dial (N : ℕ) := Bool × Fin N
abbrev Spin (N : ℕ) := Color × Dial N

def arg (z : Dial N) := π*z.2.val / N + if z.1 then π else 0
def gap (i j : Spin N) := arg i.2 - arg j.2

def turn (N : ℕ) : Equiv.Perm (Spin N) where
  toFun s := (s.1,!s.2.1,s.2.2)
  invFun s := (s.1,!s.2.1,s.2.2)
  left_inv s := by simp
  right_inv s := by simp

def swap : Color → Color
  | .cp => .cm
  | .cm => .cp
  | .sc => .sc

def flip (N : ℕ) : Equiv.Perm (Spin N) where
  toFun s := (swap s.1,s.2)
  invFun s := (swap s.1,s.2)
  left_inv s := by cases s.1 <;> simp [swap] <;> grind
  right_inv s := by cases s.1 <;> simp [swap] <;> grind

theorem half_angle (i j : Spin N) : cos (gap (turn N i) j) = -cos (gap i j) := by
  rcases i with ⟨a,b,k⟩
  cases b
  · have h : gap (turn N (a,false,k)) j = gap (a,false,k) j + π := by
      simp [gap,turn,arg]; ring
    rw [h,cos_add_pi]
  · have h : gap (turn N (a,true,k)) j = gap (a,true,k) j - π := by
      simp [gap,turn,arg]; ring
    rw [h,cos_sub_pi]

theorem both_angles (i j : Spin N) : cos (gap (turn N i) (turn N j)) = cos (gap i j) := by
  have r (x y : Spin N) : cos (gap x y) = cos (gap y x) := by
    unfold gap;rw [cos_sub,cos_sub];ring
  rw [half_angle,r i,half_angle,neg_neg,r]

end Tri
end HH

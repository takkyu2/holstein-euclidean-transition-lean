module

public import Holstein.OppositeFlip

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

structure Rich (c : ℝ) (b : d ≤ 3) (W : Activities d N L) : Prop extends Diagram c b W where
  ampl : ∀ v ∈ zone (32*c), ∀ z, (grid b L).Light (Net.inflate dust (W v z))

def Rich.marks (D : Rich c b W) (h : v ∈ zone (32*c)) (z : Config d N L) :=
  Net.draw dust_pos dust_le (D.gas v h z) (D.ampl v h z)

def add_marks (D : Rich c b W) (h : v ∈ zone (32*c)) :=
  (law p (Gas.remainder b W) v).extend (D.marks h)

def plain (v : ℝ) (z : Config d N L) :=
  let M := ensemble p (fun _ _ => 0 : Correction d N L) v
  M.energy univ z

theorem mark_formula (D : Rich c b W) (h : v ∈ zone (32*c))
    (z : Config d N L) (A : Finset (Z8.Box d L)) :
    (add_marks p D h).w (z,A) =
      exp (plain p v z - size (Z8.Box d L)*(ensemble p (Gas.remainder b W) v).pressure) *
        Net.ticket dust (W v z) A := by
  let M := ensemble p (Gas.remainder b W) v
  have x : M.energy univ z = plain p v z + log (Net.partition (W v z) univ) := by
    rw [← D.toDiagram.sum h]
    simp only [M,plain,Wall.Model.energy,bodies,full_inner,links,expense,ensemble,
      shiftSite,add_zero,sum_add_distrib]
    ring
  have q := ((grid b L).healthy (D.gas v h z) univ).1
  change (law p (Gas.remainder b W) v).w z * (Net.ticket dust (W v z) A /
    Net.partition (W v z) univ) = _
  rw [law_price,x,add_sub_right_comm,exp_add,exp_log q,mul_assoc,mul_div_cancel₀ _ q.ne']

end Tri
end HH

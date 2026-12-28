module

public import Holstein.TriSelect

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

theorem local_excess (m : 2 ≤ d) (n : d ≤ 3) (hc : 1000000 ≤ c)
    (a : Small c E) (g : u ∈ zone (32*c)) (h : v ∈ zone (32*c))
    (b : Favor p E u v) (e : v ≠ u) (i : Z8.Box d L) :
    (law p E v).prob (fun z => opposite (v-u) (z i).1) ≤ 6*tolerance c := by
  let q := law p E v
  let f := fun z : Config d N L => opposite (v-u) (z i).1
  have w (j) : q.prob f ≤ q.avg (fun z => strain (v-u) (z j).1) + tolerance c := by
    refine le_trans ?_ (add_le_add le_rfl (agree p m n hc a h i j))
    rw [Dist.prob,Dist.prob,← q.add]
    refine q.le (fun z _ => ?_)
    unfold f strain
    split_ifs <;> grind
  have y := sum_le_sum (s:=univ) fun j _ => w j
  rw [sum_const,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
    ← q.sum univ (fun z j => strain (v-u) (z j).1)] at y
  have r : q.avg (fun z => ∑ j, strain (v-u) (z j).1) ≤
      size (Z8.Box d L) * (5*tolerance c) := total_excess p a g h b e
  change q.prob f ≤ _
  apply le_of_mul_le_mul_left _ (size_pos (Z8.Box d L))
  unfold size at r ⊢
  linarith only [y,r]

theorem charge_side (m : 2 ≤ d) (n : d ≤ 3) (hc : 1000000 ≤ c)
    (a : Small c E) (g : u ∈ zone (32*c)) (h : v ∈ zone (32*c))
    (b : Favor p E u v) (e : v < u) (i j : Z8.Box d L) :
    (law p E v).prob (fun z => (z i).1 = .sc ∨ (z i).1 ≠ (z j).1) ≤ 7*tolerance c := by
  have w := local_excess p m n hc a g h b e.ne i
  simp only [opposite,gt_iff_lt,ite_eq_right (not_lt.mpr (sub_nonpos.mpr e.le))] at w
  refine le_trans ?_ ((add_le_add w (agree p m n hc a h i j)).trans_eq (by ring))
  unfold Dist.prob
  rw [← Dist.add]
  exact Dist.le _ fun _ _ => by split_ifs <;> grind

end Tri
end HH

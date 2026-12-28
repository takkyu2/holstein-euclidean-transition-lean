module

public import Holstein.UnionCell

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Z8

open Word Matrix Heat Flow
variable {d m L K : ℕ} [NeZero m] [NeZero L] {β t μ c k u : ℝ}
    {M : Op (Site (Index d m L))}

def legs (d m L : ℕ) : (Box d L × Site (Fin m)) ≃ Site (Index d m L) where
  toFun x := leg x.1 x.2
  invFun y := (y.2.1,y.1,y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [NeZero L] [NeZero m] in
theorem cell_mean (f : Site (Index d m L) → ℝ) :
    avg f = avg fun i : Box d L => avg fun x : Site (Fin m) => f (leg i x) := by
  rw [avg,← Equiv.sum_comp (legs d m L),Fintype.sum_prod_type]
  simp only [avg,Index,size_prod,← sum_div]
  rw [div_div]
  exact congrArg (_ / ·) (by ring)

omit [NeZero L] [NeZero m] in
theorem mean_uniform (M : Op (Site (Index d m L))) :
    (avg fun i => avg fun j => M i j) =
      avg fun x : Box d L => avg fun y : Box d L => uniformCell m M x y := by
  rw [cell_mean]
  simp_rw [cell_mean (M _)]
  apply congrArg avg
  funext x
  simp only [uniformCell,avg,← sum_div,div_div]
  rw [sum_comm]
  exact congrArg (_ / ·) (by ring)

end Z8
end HH

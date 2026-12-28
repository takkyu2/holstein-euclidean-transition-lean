module

public import Holstein.LawBasic

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

open Phase

namespace Dist

variable {X Y : Type} [Fintype X] [Fintype Y]
variable (p : Dist X) (q : X → Dist Y)

def extend : Dist (X × Y) where
  w z := p.w z.1 * (q z.1).w z.2
  nn z := mul_nonneg (p.nn _) ((q _).nn _)
  total := by simp only [Fintype.sum_prod_type,← mul_sum,total,mul_one]

theorem extend_avg (f : X → ℝ) :
    (p.extend q).avg (fun z => f z.1) = p.avg f := by
  simp only [avg,extend,Fintype.sum_prod_type,← sum_mul,← mul_sum,total,mul_one]

open scoped Classical

theorem extend_prob (F : X → Prop) :
    (p.extend q).prob (fun z => F z.1) = p.prob F :=
  p.extend_avg q (fun x => if F x then 1 else 0)

theorem extend_joint (F : X → Prop) (G : Y → Prop) {b : ℝ}
    (s : ∀ x, (q x).prob G ≤ b) :
    (p.extend q).prob (fun z => F z.1 ∧ G z.2) ≤ p.prob F * b := by
  rw [prob_formula,prob_formula,Fintype.sum_prod_type,sum_mul]
  refine sum_le_sum fun x _ => ?_
  by_cases h : F x
  · simp only [h,true_and,extend,ite_true]
    simp_rw [← mul_ite_zero,← mul_sum,← prob_formula]
    exact mul_le_mul_of_nonneg_left (s x) (p.nn _)
  simp [h]

end Dist

end Wall
end HH

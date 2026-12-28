module

public import Holstein.Shearer

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Dist

variable {X Y : Type} [Fintype X] [Fintype Y]

open scoped Classical

def stone (x : X) : Dist X where
  w y := if y = x then 1 else 0
  nn _ := by split <;> norm_num
  total := by simp

theorem at_stone (x : X) (f : X → ℝ) : (stone x).avg f = f x := by
  simp [stone,avg]

def push (p : Dist X) (φ : X → Y) : Dist Y where
  w y := p.prob fun x => φ x = y
  nn _ := p.prob_nn _
  total := by
    simp only [prob_formula]
    rw [sum_comm]
    simpa using p.total

theorem pushed (p : Dist X) (φ : X → Y) (g : Y → ℝ) :
    (p.push φ).avg g = p.avg fun x => g (φ x) := by
  simp only [avg,push,prob_formula,sum_mul]
  rw [sum_comm]
  simp

theorem push_prob (p : Dist X) (φ : X → Y) (P : Y → Prop) :
    (p.push φ).prob P = p.prob (fun x => P (φ x)) := by rw [prob,pushed];rfl

def twin (p : Dist X) (q : Dist Y) : Dist (X × Y) where
  w z := p.w z.1 * q.w z.2
  nn _ := mul_nonneg (p.nn _) (q.nn _)
  total := by rw [Fintype.sum_prod_type];simp [← mul_sum,p.total,q.total]

theorem paired (p : Dist X) (q : Dist Y) (g : X × Y → ℝ) :
    (p.twin q).avg g = p.avg fun x => q.avg fun y => g (x,y) := by
  rw [avg,Fintype.sum_prod_type]
  simp only [avg,twin,mul_sum,mul_assoc]

end Dist

end Wall
end HH

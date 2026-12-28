module

public import Holstein.SprigLink

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Sprig

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join Period Bend
variable {ρ₀ : Option Bool}
variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (g : E → V × V) (q : E → ℂ) (z : V → Sew.Tag)

def adjust (p : V → ℝ) (z : V → Sew.Tag) := fun v => Marks.rotate (p v) (z v)

omit [DecidableEq V] in
theorem height_split (p : V → ℝ) (i : Space S V) :
    height (lift S p) i = ∑ v, p v * total (Period.split S V i v) := by
  rw [height,Fintype.sum_prod_type]
  simp only [total,Finset.mul_sum]
  rfl

omit [DecidableEq V] in
theorem factor (p : V → ℝ) (i j : Space S V) :
    (∏ v, Marks.character ((p v : ℂ)*Complex.I/2)
      (total (Period.split S V i v) - total (Period.split S V j v))) *
        dial (lift S p) i = dial (lift S p) j := by
  simp only [Marks.character,← Complex.exp_sum,dial,height_split,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_sub,← Complex.exp_add,Finset.mul_sum,sum_div]
  rw [← sum_add_distrib]
  exact congrArg Complex.exp (sum_congr rfl fun _ _ => by ring)

omit [DecidableEq V] in
theorem pad (p : V → ℝ) (i j : Space S V) :
    Sew.pad S (adjust p z) i j * dial (lift S p) i =
      dial (lift S p) j * Sew.pad S z i j := by
  simp only [Marks.each,adjust,Marks.rotate,Sew.Tag.selected,Relay.sensor_apply,Marks.local_angle,
    prod_mul_distrib]
  rw [← factor S p i j]
  ring

theorem gauge (p : V → ℝ) (r : E → ℂ)
    (h : ∀ i, r i = q i + ↑(p (g i).1 - p (g i).2)) :
    Bend.entry S g r z = Bend.entry S g q (adjust p z) := by
  have a := (motion S g q (seq _) p r h).heat
  simp only [Bend.entry,trace,diag_apply,Matrix.mul_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  apply mul_right_cancel₀ (show dial (lift S p) i ≠ 0 from Complex.exp_ne_zero _)
  rw [mul_assoc,a j i,mul_right_comm (Sew.pad S (adjust p z) i j),pad]
  ring

end Sprig
end HH

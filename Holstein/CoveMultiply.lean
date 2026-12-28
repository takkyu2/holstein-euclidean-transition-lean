module

public import Holstein.CoveJoint

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Cove

open scoped ENNReal
open Sea
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {A B : E → ℝ≥0∞} {x v : E} {l : List E}

theorem multiply (m : Measurable A) (n : Measurable B)
    (e : ∀ v ∈ l, idle A v ∨ idle B v) (x : E) :
    mean l (fun y => A y * B y) x = mean l A x * mean l B x := by
  induction l generalizing x with
  | nil => simp [mean,scale,circle]
  | cons v l ih =>
    have g := ih (fun u t => e u (List.mem_cons_of_mem v t))
    rw [cons l (show Measurable (fun y => A y * B y) from m.mul n)]
    simp_rw [g]
    rcases e v List.mem_cons_self with s|s
    · have y : mean (v::l) A x = mean l A x := by
        simp only [cons l m,stable l s x,setLIntegral_const]
        rw [mul_comm (mean l A x),← mul_assoc,ENNReal.inv_mul_cancel band_nz band_fin,one_mul]
      simp_rw [stable l s x]
      rw [lintegral_const_mul _ (line_meas _ n x v),y,cons l n,mul_left_comm]
    have y : mean (v::l) B x = mean l B x := by
      simp only [cons l n,stable l s x,setLIntegral_const]
      rw [mul_comm (mean l B x),← mul_assoc,ENNReal.inv_mul_cancel band_nz band_fin,one_mul]
    simp_rw [stable l s x]
    rw [lintegral_mul_const _ (line_meas _ m x v),y,cons l m,mul_assoc]

end Cove
end HH

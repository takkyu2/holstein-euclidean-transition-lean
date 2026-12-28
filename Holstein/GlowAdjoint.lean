module

public import Holstein.GlowBump

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Glow

open Period Z8
variable {d L R r : ℕ} [NeZero L] {x y z : Sites d L} {i j : Fin d}

variable (F G : Sites d L → ℝ)

theorem move (w : Sites d L) : (∑ x, F x * G (x+w)) = ∑ x, F (x-w)*G x :=
  (Fintype.sum_equiv (Equiv.addRight w) _ _ (fun x => by simp))

theorem pair_sym (i : Fin d) :
    (∑ x, F x * pair G x i) = ∑ x, G x * pair F x i := by
  simp only [pair,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [move F G,move G F,add_comm]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·)
    (sum_congr rfl fun _ _ => mul_comm _ _) (sum_congr rfl fun _ _ => mul_comm _ _))
    (sum_congr rfl fun _ _ => by ring)

theorem adjoint : (∑ x, F x * lap G x) = ∑ x, G x * lap F x := by
  simp only [lap,mul_sum]
  rw [sum_comm];conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => pair_sym F G i

theorem subharmonic (p : lap F x = 0) :
    0 ≤ lap (fun y => F y ^ 2) x := by
  have h : 2*F x * lap F x ≤ lap (fun y => F y ^ 2) x := by
    simp only [lap,mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [pair]
    linarith only [sq_nonneg (F (x+Period.shift i)-F x),
      sq_nonneg (F (x-Period.shift i)-F x)]
  simpa [p] using h

end Glow
end HH

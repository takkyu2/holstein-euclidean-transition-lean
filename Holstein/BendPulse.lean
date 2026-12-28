module

public import Holstein.BendLink
public import Holstein.FoldCopies

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bend

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join

theorem pulse_sq {z : ℂ} (b : ‖z‖ ≤ 1/2) (r : Bool) : ‖pulse z r‖^2 ≤ 2 := by
  have h : (-Complex.I * (sign r:ℂ) * z / 2).re ≤ 1/4 := by
    refine (Complex.re_le_norm _).trans ?_
    have e : ‖(sign r:ℂ)‖ = 1 := by cases r <;> simp [sign]
    rw [norm_div,norm_mul,norm_mul,norm_neg,Complex.norm_I,e]
    norm_num;linarith
  rw [pulse,Complex.norm_exp,sq,← Real.exp_add]
  exact (exp_le_exp.mpr (show _ ≤ (1:ℝ)/2 by linarith only [h])).trans
    ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))

theorem offset {P : Type} [Fintype P] (x : P → ℂ) (l h : Fold.Side P) :
    Fold.join (Fold.padLeft x l) (Fold.padRight h) = Fold.join l h +
      ∑ j, (x j-1) • Fold.twin (l.arm j) (h.arm j) := by
  rw [Fold.join,Fold.pad_cross,Fold.join,add_assoc,Fold.seam,← sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
  rw [sub_smul,one_smul,add_comm,sub_add_cancel]

end Bend
end HH

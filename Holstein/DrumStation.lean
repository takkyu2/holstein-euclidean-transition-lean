module

public import Holstein.DrumAccrue
public import Holstein.MarksIsometry

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge HH.Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {N L b : ℕ} [NeZero L] [NeZero N]
    {j : 2 ≤ 3} {v p τ : ℝ} {S : Trial ρ₀}
    {a : Sites 2 L → Color} {D F : Glow.Field 2 L} {x y : Sites 2 L}
    {O : Glow.Field 2 L → ℝ≥0∞} {Q X : Finset (Sites 2 L)}
variable [NeZero S.m]
variable {P : Wall.Dist (Tri.Config 2 N L)}
open scoped Classical
open Keel

open Wall

omit [NeZero S.m] [NeZero N] in
theorem point_shift (S : Trial ρ₀) (v : ℝ) (i : Sites 2 L) (z : Tri.Config 2 N L) :
    point S v 0 (shiftSite i z) = point S v 0 z := by
  have h : tray S (v / Period.slope S.D) (shiftSite i z) = tray S (v / Period.slope S.D) z :=
    Fintype.prod_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)
  apply Complex.ofReal_injective
  rw [point_zero,point_zero,h]
  exact congrArg (_ * ·) (Marks.shift S z i (v:ℂ))

omit [NeZero N] in
theorem spatial (w : Marginal S v P) (x y i : Sites 2 L) :
    P.avg (align (x+i) (y+i)) = P.avg (align x y) := by
  let e : Equiv.Perm (Tri.Config 2 N L) :=
    ⟨shiftSite i,shiftSite (-i),fun z => by rw [shift_shift]; funext j; simp [shiftSite],
      fun z => by rw [shift_shift]; funext j; simp [shiftSite]⟩
  refine Fintype.sum_equiv e _ _ fun z => ?_
  have q : P.w z = P.w (e z) :=
    mul_left_cancel₀ (show Period.Z S 2 L v ≠ 0 from (Macro.part_pos _ _).ne')
      (by rw [← w,← w];exact (point_shift S v i z).symm)
  rw [q,add_comm x i,add_comm y i]
  rfl

variable (h : Keel.Rich j N L b τ p S v P)
include h

theorem response (x y i : Sites 2 L) :
    Keel.total j N τ p S v (Wave.defect (pitch 0 (x+i) (y+i))) 0 =
      ENNReal.ofReal (1-P.avg (align x y)) * Keel.total (L:=L) j N τ p S v 1 0 := by
  rw [h.gap (pitch_zero _ _),mul_comm]
  have eq : Keel.total (L:=L) j N τ p S v 1 0 = ENNReal.ofReal (Period.Z S 2 L v) :=
    h.volume h.weight_eq
  rw [eq,← ENNReal.ofReal_mul (show 0 ≤ Period.Z S 2 L v from (Macro.part_pos _ _).le)]
  have z (t : Tri.Config 2 N L) : Keel.defect (x+i) (y+i) t * point S v 0 t =
      Period.Z S 2 L v * (P.w t - P.w t*align (x+i) (y+i) t) := by
    rw [h.weight_eq t,Keel.defect];ring
  simp_rw [z,← mul_sum,sum_sub_distrib,P.total]
  rw [← spatial h.weight_eq x y i]
  rfl

end Drum
end HH

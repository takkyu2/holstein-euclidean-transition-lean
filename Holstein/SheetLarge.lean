module

public import Holstein.SheetGibbs

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {a : Bool}
    {S : Run} [NeZero S.m] {u v : ℝ}
    (p : Panel d N L a S v)


open Wall.Model

theorem raw_price (D : Junction) (d : ℕ) (u : ℝ)
    (r : D.r = exp u * Ratio d D.c D.x D.y D.s) (i : Color) :
    massAtPeak D i =
      exp (d * self D .cp - d * self D i + u * Wall.Model.signal i) / (2+D.r) := by
  cases i <;> simp [massAtPeak,Port.portion,massAt,self,selfEnergy,Wall.Model.signal]
  rw [← mul_sub,exp_add,mul_comm _ (exp u)]
  exact congrArg (fun x => x / (2+D.r)) r

omit [NeZero S.m] in
theorem tariff_at (r : S.D.r = exp u * Ratio d S.D.c S.D.x S.D.y S.D.s) (i : Color) (v : ℝ) :
    unitW S N (v / slope S.D) i =
      exp (offsetW S N d + fieldBase S.D*v + ((u+v) * Wall.Model.signal i - d * self S.D i)) := by
  have b : 0 < partAt S.D S.m := part_pos ..
  have t := S.D.pos
  have q : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [unitW,raw_price S.D d u r,charge_split,offsetW]
  rw [show ∀ x y z c w α β : ℝ, x+y+z+((α+β)*c-w) =
    x+(y-w+α*c)+(z+β*c) from by intros;ring]
  conv_rhs => rw [exp_add,exp_add,exp_log (by positivity)]
  field_simp

theorem large_law (r : S.D.r = exp u * Ratio d S.D.c S.D.x S.D.y S.D.s) :
    p.law = Tri.law S.D.meet (fun _ => p.logF) (u+v) := by
  have w : (keep none : Config d N L → Prop) = fun _ => True := by
    funext x; apply propext;exact ⟨fun _ => trivial,fun _ _ => Or.inl rfl⟩
  unfold Tri.law
  simp only [← w]
  apply gibbs p _ (Period.base S N d L v)
  intro x _
  rw [fee,Period.score p.sizeL S.D,← add_assoc,add_sub_cancel_right,tray_run]
  simp only [massW,tariff_at r,← Real.exp_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,size,Period.base]
  rw [← exp_add]
  congr 1
  ring

end Sheet
end HH

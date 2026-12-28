module

public import Holstein.SheetSym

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


omit [NeZero S.m] in
theorem wide_fee (p : Panel d N L a S v)
    (r : S.D.r = exp u * Ratio d S.D.c S.D.x S.D.y S.D.s) (x : Config d N L) :
    fee S v x = exp (Period.base S N d L v + plain S.D.meet (u+v) x) := by
  rw [fee,Tri.plain,Period.score p.sizeL S.D,tray_run]
  simp only [massW,tariff_at r,← Real.exp_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,size,Period.base]
  rw [← exp_add]
  congr 1
  ring

omit [NeZero N] in
theorem plane_free {R : Trial (some false)} {x y : Config d N L}
    (z : ∀ i, (x i).1 = (y i).1) (u : ℝ) :
    fee R u x = fee R u y := by
  have q (i j : Sites d L) : roadW R.D (x i) (x j) = roadW R.D (y i) (y j) := by
    have w (b : Color) : Port.face (some false) b ≠ .sc := by cases b <;> decide
    simp [roadW,Bridge.leading,w,z]
  simp only [fee,totalW,q,tray,z]

theorem sign_free {R : Trial (some true)} {x y : Config d N L}
    (h : keep (some true) x) (g : keep (some true) y) (z : ∀ i, (x i).2 = (y i).2) (u : ℝ) :
    fee R u x = fee R u y := by
  have q (i j : Sites d L) : roadW R.D (x i) (x j) = roadW R.D (y i) (y j) := by
    simp [roadW,Port.face,Tri.gap,z]
  simp only [fee,totalW,q,equal_mass _ _ _ x h,equal_mass _ _ _ y g]

theorem basic_fee {o : Option Bool} {R : Trial o}
    (p : Panel d N L a R v) {x : Config d N L} (h : keep o x)
    {B : Finset (Sites d L)} {φ : Sites d L → Bool}
    (g : Web.ConstantOn (grid p.hi L).stars (troubled (wind o a) x ∪ B) φ) :
    fee R v (repaint (Macro.turn a 1) φ x) = fee R v x := by
  rcases choice p with rfl|rfl
  · obtain ⟨l,_,r⟩ := (show Atlas.Bias d a R.D from p.view.choice)
    rw [wide_fee p r,wide_fee p r,plain_same R.D.meet _ (w:=Macro.turn a 1) g]
  cases a
  · apply plane_free
    intro i
    unfold repaint
    split
    · rw [mirror,ite_eq_right (by norm_num [Macro.turn])];rfl
    rfl
  apply sign_free ((keep_mirror _ _ _ _).2 h) h
  intro i
  unfold repaint
  split
  · rw [mirror,ite_eq_left (by norm_num [Macro.turn])];rfl
  rfl

end Sheet
end HH

module

public import Holstein.SheetHardLimit
public import Holstein.SheetWalk

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {v : ℝ}
    {S : Trial (some false)} [NeZero S.m]
    (p : Panel d N L false S v)


omit [NeZero N] in
theorem same_chip (a : Bool) (S : Trial (some a)) (b : Color) (h : b ≠ .sc) (w : ℝ) :
    chip S N w b = chip S N w .cp := by
  cases a <;> cases b <;>
    simp [Period.chip,unitW,Period.bill,massAtPeak,Port.portion,peak,zsum,Port.face,
      tip,poleM,poleP,Cell.pole,add_comm] at h ⊢

omit [NeZero L] in
theorem equal_mass (a : Bool) (S : Trial (some a)) (w : ℝ) (x : Config d N L)
    (h : keep (some a) x) :
    tray S w x = exp (size (Sites d L) * log (chip S N w .cp)) := by
  have y := (chip_pos S w N (NeZero.pos _) .cp).2.mpr (Or.inr (by decide))
  unfold tray
  have q (i : Sites d L) := same_chip a S (x i).1 ((h i).resolve_left (by simp)) w (N:=N)
  simp only [q,prod_const,card_univ,size,exp_nat_mul,exp_log y]

theorem binary_law (p : Panel d N L false S v) :
    p.law = boltz ((Ising p 0).energy univ) (keep (some false)) (Sheet.allowed d N L _) := by
  refine gibbs p _ (size (Sites d L) * log (chip S N (v / Period.slope S.D) .cp) +
    size (Roads d L) * pedestal S.D) ?_
  intro x h
  rw [fee,equal_mass false _ _ x h,← exp_add,Wall.Model.energy,ising_edges p x h]
  simp only [Wall.Model.bodies,Ising,modelCost,zero_mul,zero_add]
  congr 1
  ring

theorem confidence {o : Option Bool} {R : Trial o} [NeZero R.m] (p : Panel d N L false R v) :
    Confident p.law := by
  apply honest
  cases o with
  | none => exact biased_agree p
  | some a =>
    have e : false = a := p.view.choice
    subst a
    rw [binary_law p]
    exact hard_prob p

end Sheet
end HH

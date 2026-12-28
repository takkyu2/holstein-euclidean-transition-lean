module

public import Holstein.SheetControl
public import Holstein.SheetLarge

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

def large (p : Panel d N L a S v) (y : ℝ) :=
  ensemble S.D.meet (fun _ => p.logF) y

omit [NeZero N] [NeZero S.m] in
theorem guard (p : Panel d N L a S v) (y : ℝ) :
    (large p y).Control (stiffness S.D.c S.D.s) (32*S.D.c) 1 (Tri.turn N) := by
  let M := large p y
  exact check_control (f:=M.cost) (n:=M.nonneg) p y
    (edge_turn S.D.meet (E:=fun _ => p.logF) (u:=y)) (fun b i j =>
    edge_mean S.D.meet (E:=fun _ => p.logF) (u:=y) i j b)

theorem biased_agree (p : Panel d N L a S v) (i j : Sites d L) :
    p.law.prob (fun x => (x i).1 ≠ (x j).1) ≤ tolerance S.D.c := by
  obtain ⟨z,_,r⟩ := (show Atlas.Bias d a S.D from p.view.choice)
  rw [large_law p r]
  exact Sheet.agree p (large p (z+v)) rfl rfl (guard p _) (Tri.strong S.D.meet p.cold) i j

end Sheet
end HH

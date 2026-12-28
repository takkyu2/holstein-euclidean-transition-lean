module

public import Holstein.SheetTransfer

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


def interchange (a : Bool) (b : Color) (i : Sites d L) : Equiv.Perm (Config d N L) :=
  Equiv.piCongrRight fun j => if j=i then
    Equiv.prodCongr (Equiv.swap b (good a)) (Equiv.refl _) else Equiv.refl _

omit [NeZero L] [NeZero N] in
theorem change_site (i : Sites d L) (x : Config d N L) (a : Bool) :
    (interchange a (x i).1 i x i).1 = good a := by simp [interchange]

omit [NeZero L] [NeZero N] in
theorem intact (i : Sites d L) (x : Config d N L) (a : Bool) (b : Color) :
    Same {i}ᶜ x (interchange a b i x) := by
  intro j h
  simp only [mem_compl,mem_singleton] at h
  simp [interchange,h]

theorem lead (p : Panel d N L a S v) (i : Sites d L) (x : Config d N L)
    (e : i ∈ troubled (Macro.turn a 1) x) :
    p.law.w x ≤ dust * p.law.w (interchange a (x i).1 i x) := by
  classical
  obtain ⟨z,j,r⟩ := (show Atlas.Bias d a S.D from p.view.choice)
  have t := trade p j i x _ (intact i x a (x i).1) (mem_filter.mp e).2 (change_site i x a)
  rw [large_law p r,law_price,law_price,dust,← exp_add,exp_le_exp]
  unfold large at t
  linarith

end Sheet
end HH

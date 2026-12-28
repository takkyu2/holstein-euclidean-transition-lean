module

public import Holstein.KeelPanel
public import Holstein.SheetMinor

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {d N L : ℕ} [NeZero L] [NeZero N]
    {j : d ≤ 3} {u v : ℝ} {S : Trial ρ₀} [NeZero S.m]
    {P : Wall.Dist (Tri.Config d N L)}
open scoped Classical

theorem panel (p : Sheet.Panel d N L true S v) (f : Frost S.D.c) (y : Extra S) :
    Stable p.hi N L S v p.law := by
  have m := panel_marginal p
  have z := panel_effective p f y
  cases ρ₀ with
  | none =>
    obtain ⟨M,a,t,k⟩ := panel_sparse p
    refine stable z f m ?_ M a t k
    intro i
    exact le_trans (p.law.prob_mono fun _ _ h => (mem_filter.mp h).2) (Sheet.minority p i)
  | some a =>
    obtain rfl := (show true = a from p.view.choice)
    exact ⟨z,intensity_pay _,f.1,planar _ _ _ _ _ _ _ _,m,planar_few _ _⟩

end Keel
end HH

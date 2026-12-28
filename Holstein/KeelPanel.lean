module

public import Holstein.KeelEffective
public import Holstein.SheetPlate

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

omit [NeZero S.m] [NeZero L] [NeZero N] in
theorem planar_few (P : Wall.Dist (Tri.Config d N L)) (c : ℝ) :
    Scarce (some true) c P := by
  intro x
  rw [P.prob_formula]
  simp only [bright,notMem_empty,ite_false,sum_const_zero]
  exact mul_nonneg (by norm_num) (exp_pos _).le

theorem panel_marginal (p : Sheet.Panel d N L true S v) :
    Marginal S v p.law := by
  intro x
  apply Complex.ofReal_injective
  rw [point_zero]
  exact Sheet.share p x

omit [NeZero N] [NeZero S.m] in
theorem panel_effective (p : Sheet.Panel d N L true S v) (f : Frost S.D.c) (y : Extra S) :
    Effective p.hi N L S v :=
  effective p.hi p.lo p.sizeL p.period p.sizeN p.hop p.in_zone p.view.limit f y

theorem panel_sparse {R : Run} [NeZero R.m] (p : Sheet.Panel d N L true R v) :
    ∃ M : Wall.Model (Sites d L) (Tri.Spin N), M.col = Prod.fst ∧ M.dirs = axes d L ∧
      M.Sparse ∅ (R.D.c/10) p.law := by
  obtain ⟨z,_,r⟩ := (show Atlas.Bias d true R.D from p.view.choice)
  refine ⟨Sheet.large p (z+v),rfl,rfl,?_⟩
  rw [Sheet.large_law p r]
  exact (Sheet.large p (z+v)).periodic_sparse rfl p.lo p.hi
    (Tri.has_colors R.D.meet _ _) (Sheet.guard p _) (Tri.strong R.D.meet p.cold)
    (by linarith only [p.cold]) le_rfl (by linarith only [(Tri.allowed p.cold).2])
    (Tri.available d N L)

end Keel
end HH

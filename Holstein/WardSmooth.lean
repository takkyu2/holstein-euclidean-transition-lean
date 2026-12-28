module

public import Holstein.WardRoad
public import Holstein.ResponseZ

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Ward

open Word Matrix Product Heat Flow Macro Transport Gauge

variable {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ)
    (t μ β : ℝ) (K : ℕ)


def sheet (A : Edge X → ℝ) := onReal (cutFlux w t μ β A K) 1

theorem smooth : ContDiff ℝ 2 (sheet w t μ β K) := by
  let z (A : Edge X → ℝ) := peierls A 1
  have p (e : Edge X) (r : Bool) :
      ContDiff ℝ 2 (fun A => z A e r) := by
    have w : ContDiff ℝ 2 (fun A : Edge X → ℝ => (A e : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Edge X => ℝ) e)
    unfold z peierls
    fun_prop
  have m (e : Edge X) : ContDiff ℝ 2 (fun A => edgeC K e (z A e)) := by
    unfold edgeC
    exact ContDiff.sum fun r _ => ContDiff.sum fun _ _ =>
      (p e r).fun_smul (contDiff_const)
  have h : ContDiff ℝ 2 (fun A => kineticC K w (z A)) :=
    by unfold kineticC; exact ContDiff.sum fun e _ => contDiff_const.fun_smul (m e)
  have y : ContDiff ℝ 2 (fun A => generator K w t μ β (z A)) :=
    by unfold generator shiftC; exact contDiff_const.add (contDiff_const.fun_smul ((contDiff_const.fun_smul h).add contDiff_const))
  have e : ContDiff ℝ 2 (NormedSpace.exp : COp (Basis X K) → COp (Basis X K)) :=
    contDiff_iff_contDiffAt.mpr fun i => (NormedSpace.exp_analytic (𝕂:=ℝ) i).contDiffAt
  change ContDiff ℝ 2 (fun A => sheet w t μ β K A)
  simp only [sheet,onReal,cutFlux,cutZ,Matrix.one_mul,Complex.ofReal_one]
  exact Complex.reCLM.contDiff.comp
    (((traceLinearMap (Basis X K) ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp
      (e.comp y))

end Ward
end HH

module

public import Holstein.PeriodCorner

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Fold

open Word Matrix

open Wall Wall.Model

/-- At fixed side length the allowance need not vanish when the
oscillator cutoff goes to infinity. Comparing two points doubles it. -/
theorem fix_corner {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B γ r : ℝ}
    (b : 0 ≤ B) (u : ∀ x ∈ zone B, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (h : ∀ᶠ n in atTop, ∃ y ∈ Wall.Model.middle B, Ridge (f n) B y γ r) :
    ∃ y ∈ Wall.Model.middle B, Ridge g B y γ (2*r) := by
  obtain ⟨N,t⟩ := eventually_atTop.1 h
  choose y p q using fun n : ℕ => t (n+N) (by omega)
  obtain ⟨a,j,φ,k,l⟩ := isCompact_Icc.tendsto_subseq p
  refine ⟨a,j,fun x hx => ?_⟩
  have e := (tendsto_add_atTop_nat N).comp k.tendsto_atTop
  have m : a ∈ zone B := by
    unfold rangeField at j
    unfold zone rangeField
    constructor <;> linarith [j.1,j.2]
  have A := (tendsto_const_nhds (x:=a)).sub l
  have X := (tendsto_const_nhds (x:=x)).sub l
  have z := ((X.abs.const_mul γ).add_const r).add ((A.abs.const_mul γ).add_const r)
  have w := (((u x hx).comp e).sub ((u a m).comp e)).sub
    ((X.max (tendsto_const_nhds (x:=0))).sub (A.max (tendsto_const_nhds (x:=0))))
  have t := le_of_tendsto_of_tendsto' w.abs z (fun n => by
    dsimp only [Function.comp_def]
    have z' := (abs_sub_le (f (φ n+N) x - f (φ n+N) (y (φ n)) - max (x-y (φ n)) 0)
      0 (f (φ n+N) a - f (φ n+N) (y (φ n)) - max (a-y (φ n)) 0))
    rw [sub_zero,zero_sub,abs_neg] at z'
    refine le_trans ?_ (z'.trans (add_le_add (q _ x hx) (q _ a m)))
    exact le_of_eq (congrArg (fun z : ℝ => |z|) (by ring)))
  simpa only [sub_self,abs_zero,max_self,sub_zero,mul_zero,zero_add,add_assoc,← two_mul] using t

end Fold
end HH

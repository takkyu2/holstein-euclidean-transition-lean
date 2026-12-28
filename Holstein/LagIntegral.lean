module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Holstein.Ordinary

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Bridge

open MeasureTheory Matrix Heat Flow Word Macro Transport EndTrace Moment Phase T5


def phaseSign (s r : Bool) : ℝ := if s=r then 1 else -1
def primitive (s r : Bool) (u : ℝ) :=
  -phaseSign s r/2 * exp (-2 + 2*phaseSign s r*exp (-u))
def atInfinity (s r : Bool) := -phaseSign s r/2 * exp (-2)

theorem deriv_primitive (s r : Bool) (u : ℝ) :
    HasDerivAt (primitive s r) (exactAmp s r u ^ 2) u := by
  have a := (((((hasDerivAt_id' u).neg.exp).const_mul (2*phaseSign s r)).const_add
    (-2)).exp).const_mul (-phaseSign s r/2)
  have b : exactAmp s r u ^ 2 = exp (-2 + 2*phaseSign s r*exp (-u)) * exp (-u) := by
    unfold exactAmp phaseSign
    rw [sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [b]
  simp only [Pi.neg_apply] at a
  convert a using 1
  · rfl
  unfold phaseSign
  split <;> ring

theorem limit_primitive (s r : Bool) :
    Tendsto (primitive s r) atTop (𝓝 (atInfinity s r)) := by
  have h := ((((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
    (2*phaseSign s r)).const_add (-2)).rexp).const_mul (-phaseSign s r/2)
  unfold primitive
  simpa only [Function.comp_def,atInfinity,mul_zero,add_zero] using h

theorem lag_integrable (s r : Bool) :
    IntegrableOn (fun u => exactAmp s r u ^ 2) (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun u _ => deriv_primitive s r u)
    (fun _ _ => sq_nonneg _) (limit_primitive s r)

theorem lag_integral (s r : Bool) :
    (∫ u in Set.Ioi 0, exactAmp s r u ^ 2) = if s=r then Δ * J else J := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun u _ => deriv_primitive s r u)
    (fun _ _ => sq_nonneg _) (limit_primitive s r)]
  have e : exp 2 * exp (-2) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  simp only [atInfinity,primitive,phaseSign,neg_zero,Real.exp_zero,mul_one]
  split
  · norm_num [Δ,J]
    linear_combination (exp (-2)-1)/2 * e
  · rw [show (-2:ℝ)+2*(-1) = -2 + -2 by ring,Real.exp_add,J]
    ring

end Bridge
end HH

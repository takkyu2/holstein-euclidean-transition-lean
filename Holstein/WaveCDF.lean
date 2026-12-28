module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {f g h : ℝ → ℝ}

structure Density (f : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < f x
  cont : Continuous f
  int : Integrable f

def mass (f : ℝ → ℝ) := ∫ x, f x
def cumulative (f : ℝ → ℝ) (x : ℝ) := (∫ u in Set.Iic (0:ℝ), f u) + ∫ u in (0:ℝ)..x, f u

variable (p : Density f)
include p

theorem Density.size : 0 < mass f :=
  integral_pos_of_integrable_nonneg_ne_zero p.cont p.int (fun x => (p.pos x).le) (p.pos 0).ne'

theorem Density.rate (x : ℝ) : HasDerivAt (cumulative f) (f x) x :=
  (intervalIntegral.integral_hasDerivAt_right (a:=0) p.int.intervalIntegrable
    (p.cont.stronglyMeasurableAtFilter _ _) (p.cont.continuousAt (x:=x))).const_add _

theorem Density.inc : StrictMono (cumulative f) :=
  strictMono_of_deriv_pos fun x => (p.rate x).deriv.symm ▸ p.pos x

theorem Density.bottom : Tendsto (cumulative f) atBot (𝓝 0) := by
  have r := (intervalIntegral_tendsto_integral_Iic 0 p.int.integrableOn
    (show Tendsto (fun x : ℝ => x) atBot atBot from tendsto_id)).neg.const_add (∫ u in Set.Iic (0:ℝ), f u)
  rw [add_neg_cancel] at r
  refine r.congr fun x => ?_
  rw [cumulative,intervalIntegral.integral_symm x 0]

theorem Density.top : Tendsto (cumulative f) atTop (𝓝 (mass f)) := by
  have r := (intervalIntegral_tendsto_integral_Ioi 0 p.int.integrableOn
    (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)).const_add (∫ u in Set.Iic (0:ℝ), f u)
  have h := integral_add_compl (s:=Set.Iic 0) measurableSet_Iic p.int
  rw [Set.compl_Iic] at h
  rw [h] at r
  exact r

theorem Density.inside (x : ℝ) : cumulative f x ∈ Set.Ioo 0 (mass f) := by
  constructor
  · exact lt_of_le_of_lt (le_of_tendsto p.bottom (eventually_le_atBot (x-1) |>.mono
      fun _ h => p.inc.monotone h)) (p.inc (by linarith : x-1 < x))
  exact lt_of_lt_of_le (p.inc (by linarith : x < x+1))
    (ge_of_tendsto p.top ((eventually_ge_atTop (x+1)).mono fun _ h => p.inc.monotone h))

end Wave
end HH

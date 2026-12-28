module

public import Holstein.WaveIntegral

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : E → ℝ}
    {A B : E → ℝ≥0∞} {l j o : List E}

theorem over_orbit {x y : E}
    (h : ∀ v ∈ space l, A (x+v) = B (y+v)) : over l A x = over l B y := by
  induction l generalizing x y with
  | nil =>
    have t := h 0 (Submodule.zero_mem _)
    rw [add_zero,add_zero] at t
    exact t
  | cons d l ih =>
    rw [over,over]
    refine lintegral_congr fun t => ih fun v p => ?_
    rw [add_assoc,add_assoc]
    exact h _ (space_iff.mpr ⟨t,v,p,rfl⟩)

theorem over_factor {x y : E} {a : ℝ≥0∞} (n : a ≠ ⊤)
    (h : ∀ v ∈ space l, A (x+v) = a*B (y+v)) : over l A x = a*over l B y := by
  have u := over_orbit (B:=fun p => a*B p) h
  rwa [over_scale _ _ n] at u

theorem reduce_delta {x y : E} {s : ℝ} (u : allowed l U) (v : allowed l V)
    (h : ∀ z ∈ space l, U (x+z) = s + V (y+z)) :
    reduce l U x = s + reduce l V y := by
  have t : over l (flux U) x = ENNReal.ofReal (exp (-s)) * over l (flux V) y := by
    refine over_factor ENNReal.ofReal_ne_top (fun w p => ?_)
    rw [flux,h w p,neg_add,Real.exp_add,ENNReal.ofReal_mul (exp_pos _).le];rfl
  rw [over_flux u,over_flux v,flux,flux,← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add] at t
  have p := congrArg ENNReal.toReal t
  rw [ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_ofReal (exp_pos _).le,
    Real.exp_eq_exp,← neg_add,neg_inj] at p
  exact p

end Wave
end HH

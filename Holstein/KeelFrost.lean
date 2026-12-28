module

public import Holstein.KeelCool

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period
variable {ρ₀ : Option Bool} {c : ℝ} {S : Trial ρ₀}

theorem frost : ∀ᶠ c : ℝ in atTop, Frost c := by
  obtain ⟨A,a,w⟩ := Arc.tail_small
  filter_upwards [extra_fare a,small_rate 10000000 (by norm_num),
    grow_rate.eventually (eventually_ge_atTop (100*Arc.length)),
    grow_level.eventually (eventually_ge_atTop 12),
    eventually_ge_atTop (1000*Arc.price)] with c e h r g f
  have y := Trunk.rate_min (level c)
  have p : 0 ≤ c := by linarith only [h,y]
  refine ⟨h,fun τ hp t u => ⟨hp,⟨?_,?_⟩,r,?_,?_⟩⟩
  · unfold Arc.strength Arc.α
    linarith only [t,h,y]
  · unfold Arc.strength Arc.α
    linarith only [u,p,broad p g]
  · unfold Arc.strength Arc.α
    linarith only [t,p,f]
  intro x l
  rw [Melt.mark,ite_eq_left rfl]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left (w τ x l) (by positivity : 0 ≤ 2*π)).trans (e τ t)

end Keel
end HH

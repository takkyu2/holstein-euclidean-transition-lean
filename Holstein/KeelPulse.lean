module

public import Holstein.KeelHigh

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {d m N L : ℕ} [NeZero m] [NeZero L] [NeZero N]
    {j : d ≤ 3} {u v c t k : ℝ} {R : Book ρ₀} {D : Junction}
open Z8
open scoped Classical

def Stiff (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ᶠ n in atTop, ∀ F : Roads d (phaseIndex n+3) → ℝ, transverse F →
    scale m t/6 * Z8.intensity F ≤ Z8.pulse m c t k F

theorem High.stiff (w : High d m c t k) : Stiff d m c t k := by
  obtain ⟨g,b,j,o,R,v,rfl,rfl,h⟩ := w
  have r := R.positive
  have s := scale_pos m g
  filter_upwards [h] with n a F e
  have p : 0 < beta R.c m t := zero_lt_one.trans_le b
  refine ge_of_tendsto (flux_limit d m (phase_shape n).1 t
    (field m t (R.h m + v / Atlas.scale R m)) p (Bend.attach F m)).1 ?_
  filter_upwards [a] with K i
  obtain ⟨P,z⟩ := i
  have l := z.axial g e
  rw [tap,Period.clock] at l
  refine le_trans ?_ (div_le_div_of_nonneg_right l p.le)
  change _ ≤ R.c/6 * Z8.intensity F / beta R.c m t
  unfold beta
  exact le_of_eq (by field_simp)

end Keel
end HH

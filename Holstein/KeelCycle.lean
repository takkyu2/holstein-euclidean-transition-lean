module

public import Holstein.KeelPulse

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

def Flowing (d m : ℕ) [NeZero m] (c t k : ℝ) :=
  0 < scale m t/6 ∧ Stiff d m c t k ∧
    ∀ᶠ n in atTop, ∀ i : Fin d, scale m t/6 ≤ cycle d m (phaseIndex n+3) c t k i

theorem High.flowing (w : High d m c t k) (D : Junction) (r : D.c = c) :
    Flowing d m c t k := by
  subst c
  refine ⟨div_pos (scale_pos _ w.1) (by norm_num),w.stiff,?_⟩
  have b : 0 < beta D.c m t := zero_lt_one.trans_le w.2.1
  filter_upwards [w.stiff] with n a i
  rw [relocate D m k,cycle_eq D (phase_shape n).1 b,← relocate,Z8.ratio]
  refine (le_div_iff₀ ?_).mpr (a _ (straight_transverse i))
  rw [straight_norm];positivity

end Keel
end HH

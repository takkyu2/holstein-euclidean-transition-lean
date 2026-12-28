module

public import Holstein.KeelPair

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

def pairFloor := (exp (-2)/6)^2 * (1/2)

theorem pairFloor_pos : 0 < pairFloor := by unfold pairFloor;positivity

def LongPair (m : ℕ) [NeZero m] (c t k : ℝ) :=
  ∀ᶠ n in atTop, ∀ x y : Z8.Box 3 (phaseIndex n+3), x ≠ y →
    pairFloor ≤ pairing m t (beta c m t) (field m t k) x y

theorem High.long_pair (w : High 3 m c t k) : LongPair m c t k := by
  obtain ⟨g,b,j,o,R,v,rfl,rfl,h⟩ := w
  filter_upwards [h] with n a x y e
  refine ge_of_tendsto (pairing_limit (phase_shape n).1 b x y) ?_
  filter_upwards [a] with K i
  obtain ⟨P,z⟩ := i
  have l := z.bare g e
  rw [Period.clock] at l
  refine le_trans ?_ l.ge
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (base_amp _) 2) (three z x y)
    (by norm_num) (sq_nonneg _)

end Keel
end HH

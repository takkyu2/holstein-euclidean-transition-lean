module

public import Holstein.CanopyUnion
public import Holstein.CanopyHalo

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {d N L b : ℕ} [NeZero L]
    {j : d ≤ 3} {v p τ : ℝ} {S : Trial ρ₀}
    {a : Sites d L → Color} {D F : Glow.Field d L} {x y : Sites d L}
    {O : Glow.Field d L → ℝ≥0∞} {Q X : Finset (Sites d L)}
variable (s : Scene j N L b τ p S v)

theorem cap_le (b : ℕ) : cap b ≤ 1 :=
  exp_le_one_iff.mpr (by linarith only [Trunk.rate_min b])

include s in
theorem Scene.marks (m : 256*p ≤ Gas.Net.decay * cap b) :
    Canopy.Thin (mass (L:=L) j N τ p S v) (fun i => i.2) (10000000*Trunk.rate b) := by
  intro C
  rw [sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun a _ => ?_
  have q := Deck.sparse (s.good a) s.side τ (dark ρ₀ a) C (cap_pos _) (cap_le _) m
  have u : Rail.pos (-(10000000*Trunk.rate b)*C.card) = ENNReal.ofReal (cap b ^ C.card) := by
    rw [Rail.pos,mul_comm,exp_nat_mul,cap]
  simp only [mass,segment,← sum_filter,← mul_sum,u]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left q bot_le

end Keel
end HH

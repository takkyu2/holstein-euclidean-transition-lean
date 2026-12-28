module

public import Holstein.DeckPay

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Deck

open scoped ENNReal
open Period Wave Glow Globe Grove Trunk Rail Flip Sea Cove
variable {d L b n m N : ℕ} [NeZero L] {x y z : Sites d L}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ p t : ℝ} {u v : Loop.Chain d L ℤ}
    {i j : Roads d L} {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}

theorem mass_pay (g : Probe (Arc.strength τ) D) (B : Finset (Roads d L)) :
    mass τ B 0 ≤ (1+ENNReal.ofReal (amount τ B D))*mass τ B D := by
  have a (v : Glow.Field d L) : Measurable (fun F => bond τ B (F+v)) :=
    (bond_meas τ B).comp (show Continuous (fun F => F+v) by fun_prop).measurable
  have j : Measurable (fun F => bond τ B (F+D) + bond τ B (F+ -D)) := (a D).add (a (-D))
  have q := Cove.mono (axes d L) (pair_bond (amount_bound g B)) 0
  rw [Cove.mean_mul _ (bond_meas ..),Cove.mean_mul _ j,Cove.mean_add _ (a D) (a (-D)),
    ← Cove.shift,← Cove.shift,zero_add,zero_add] at q
  change 2*mass τ B 0 ≤ _ * (mass τ B D+mass τ B (-D)) at q
  rw [mass_even,← two_mul,mul_left_comm] at q
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp q

omit [NeZero L] in
theorem length_le (g : Probe k D) (h : 6 ≤ k) : 6*lengthSq D ≤ 1 := by
  have t := (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans g.1
  simpa only [lengthSq,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal t

end Deck
end HH

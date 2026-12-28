module

public import Holstein.KeelGauge
public import Holstein.KeelScore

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
include s

theorem Scene.value (a : Sites d L → Color) (D : Glow.Field d L) (f : Sites d L → ℝ) :
    truth S v a D f = Gas.Net.partition (weight S v a (D+grad f)) univ *
      exp (bill S.D a (D+grad f)) := by
  let u := v / Period.slope S.D
  have q := Bough.total (streets d L) univ S (tags a u 0) (fun i => (D+grad f) i) u (fun _ => rfl)
  rw [Bough.whole _ _ _ _ (Shard.cover _ s.low),unpaid,rotation] at q
  have y := congrArg Complex.re q
  simp only [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero] at y
  change sample S a u (streets d L) D f =
    Gas.Net.partition (Bough.note (streets d L) S (tags a u 0) (fun i => (D+grad f) i)) univ * _
  rw [y,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]
  rfl

theorem Scene.pos (a : Sites d L → Color) (D : Glow.Field d L) (f : Sites d L → ℝ) :
    0 < truth S v a D f := by
  rw [s.value]
  exact mul_pos ((Gas.grid j L).healthy ((s.good a).seed _).toLight univ).1 (exp_pos _)

end Keel
end HH

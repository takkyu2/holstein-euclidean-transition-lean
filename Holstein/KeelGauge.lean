module

public import Holstein.KeelScene

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {d N L b : ℕ} [NeZero L] [NeZero N]
    {j : d ≤ 3} {v p τ : ℝ} {S : Trial ρ₀}
    {a : Sites d L → Color} {D F : Glow.Field d L} {x y : Sites d L}
    {O : Glow.Field d L → ℝ≥0∞} {Q X : Finset (Sites d L)}

theorem rotation (S : Trial ρ₀) (u : ℝ) (a : Sites d L → Color)
    (D : Glow.Field d L) (f : Sites d L → ℝ) :
    Bend.entry S (streets d L) (fun i => ((D+grad f) i:ℂ)) (tags a u 0) =
      Bend.entry S (streets d L) (fun i => (D i:ℂ)) (tags a u f) := by
  rw [Sprig.gauge S _ (fun i => (D i:ℂ)) _ f _
    (fun e => by rw [PiLp.add_apply,Complex.ofReal_add];rfl)]
  congr 1
  funext i
  simp [Sprig.adjust,Marks.rotate,tags]

theorem unpaid (S : Trial ρ₀) (u : ℝ) (a : Sites d L → Color) (F : Glow.Field d L) :
    (∏ i, Bough.toll (streets d L) S.D (tags a u 0) (fun e => (F e:ℂ)) i) =
      (exp (-(bill S.D a F)):ℂ) := by
  simp only [bill,Bough.toll,Bough.price_real,tags,← Complex.exp_sum,
    ← sum_neg_distrib,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_sum]

end Keel
end HH

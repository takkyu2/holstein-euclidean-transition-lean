module

public import Holstein.KeelGrid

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
variable (s : Scene j N L b τ p S v)

def point (S : Trial ρ₀) (v : ℝ) (D : Glow.Field d L) (t : Tri.Config d N L) :=
  tray S (v / Period.slope S.D) t * truth S v (fun i => (t i).1) D (fun i => Tri.arg (t i).2)

def defect (x y : Sites d L) (t : Tri.Config d N L) := 1 - align x y t

def factor (N : ℕ) (S : Trial ρ₀) (v : ℝ) (a : Sites d L → Color) :=
  ENNReal.ofReal (coin S N v a) * (counter N d L * Rail.pos (bill S.D a 0))

def segment (j : d ≤ 3) (N : ℕ) (τ p : ℝ) (S : Trial ρ₀) (v : ℝ)
    (a : Sites d L → Color) (Q : Finset (Sites d L)) (O : Glow.Field d L → ℝ≥0∞) (D : Glow.Field d L) :=
  factor N S v a * Deck.portion j τ p (weight S v a) (dark ρ₀ a) Q O D

include s in
theorem Scene.nn (D : Glow.Field d L) (x : Tri.Config d N L) : 0 ≤ point S v D x :=
  mul_nonneg (coin_nn S v (fun i => (x i).1) N) (s.pos _ D _).le

omit [NeZero N] [NeZero L] in
theorem defect_nn (x y : Sites d L) (t : Tri.Config d N L) : 0 ≤ defect x y t :=
  sub_nonneg.mpr (cos_le_one _)

end Keel
end HH

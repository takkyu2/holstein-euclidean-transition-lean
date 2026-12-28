module

public import Holstein.KeelBeam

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

def counter (N d L : ℕ) := (Fintype.card (Sites d L → Tri.Dial N):ℝ≥0∞)

include s in
theorem Scene.quadrature (a : Sites d L → Color) (u : Wick.Tiny D) (m : Continuous O)
    (o : Rail.periodic O) {h : (Sites d L → ℝ) → ℝ} (z : ∀ f, 0 ≤ h f)
    (q : ∀ f, O (D+grad f) = ENNReal.ofReal (h f))
    (g : Fixed N (fun f => h f*truth S v a D f)) :
    counter N d L * (Rail.pos (bill S.D a 0) *
      ∑ Q, Deck.portion j τ p (weight S v a) (dark ρ₀ a) Q O D) =
      ENNReal.ofReal (∑ t : Sites d L → Tri.Dial N, h (angles t)*truth S v a D (angles t)) := by
  let w := Deck.sweep j τ p (weight S v a) (dark ρ₀ a) O
  have e : Measurable w := Deck.sweep_meas (s.good a) s.side m τ _
  have b : Rail.periodic w := Deck.sweep_period (s.good a) s.side o τ _
  have p : Rail.periodic (fun y => Rail.pos (bill S.D a 0) * w y) :=
    fun k => ⟨(b k).1,fun x => congrArg (_ * ·) ((b k).2 x)⟩
  rw [← Deck.sweep_mean (s.good a) s.side m,← Cove.mean_mul _ e]
  exact Cove.sample (angles (V:=Sites d L) (N:=N)) (measurable_const.mul e) p D _
    (s.collect a u z q g)

end Keel
end HH

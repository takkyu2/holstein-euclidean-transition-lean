module

public import Holstein.KeelOutput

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

abbrev Sample (d L : ℕ) := (Sites d L → Color) × Finset (Sites d L)

def marked (j : d ≤ 3) (o : Option Bool) (i : Sample d L) :=
  Deck.sites j (dark o i.1) i.2

def mass (j : d ≤ 3) (N : ℕ) (τ p : ℝ) (S : Trial ρ₀) (v : ℝ) (i : Sample d L) :=
  segment j N τ p S v i.1 i.2 1 0

def total (j : d ≤ 3) (N : ℕ) (τ p : ℝ) (S : Trial ρ₀) (v : ℝ)
    (O : Glow.Field d L → ℝ≥0∞) (D : Glow.Field d L) :=
  ∑ i : Sample d L, segment j N τ p S v i.1 i.2 O D

def invoice (j : d ≤ 3) (N b : ℕ) (τ p : ℝ) (S : Trial ρ₀) (v : ℝ) (x : Sites d L) :=
  ∑ i : Sample d L, Deck.risk b (Arc.strength τ) (marked j ρ₀ i) (dark ρ₀ i.1) x *
    mass j N τ p S v i

include s in
theorem Scene.entry (i : Sample d L) :
    Crest.Law b (Arc.strength τ) (fun F => segment j N τ p S v i.1 i.2 (Wave.defect F) 0)
      (segment j N τ p S v i.1 i.2 1)
      (fun x => Deck.risk b (Arc.strength τ) (marked j ρ₀ i) (dark ρ₀ i.1) x *
        mass j N τ p S v i) := by
  have t := (Deck.law (s.good i.1) s.side s.low s.heat (dark ρ₀ i.1) i.2).scale (factor N S v i.1)
  simp only [mul_left_comm (factor N S v i.1) (Deck.risk _ _ _ _ _)] at t
  exact t

include s in
theorem Scene.law :
    Crest.Law b (Arc.strength τ) (fun F => total (L:=L) j N τ p S v (Wave.defect F) 0)
      (total j N τ p S v 1) (invoice j N b τ p S v) :=
  Crest.Law.join (s:=(univ : Finset (Sample d L))) fun i _ => s.entry i

end Keel
end HH

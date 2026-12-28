module

public import Holstein.MeltLip
public import Holstein.MeltSeparate

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Melt

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea
open Mode
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {r₀ : Roads d L → Mode} {R : Glow.Field d L → ℝ}

theorem Smooth.sound (s : Smooth (Arc.strength τ) M R) (h : Rule b τ)
    (a : M ⊆ C) (p : Roads d L → Mode) :
    Sound b (Arc.strength τ) C (energy τ R p) := by
  intro Y l q t
  refine ⟨(unit_pos _).le,?_,?_,s.parity h p,
    fun A e => separate (s.sep _ _ q (a.trans t) _ e) _ _,fun A _ => s.lipschitz h p A⟩
  · intro V X
    linarith only [(abs_le.mp (s.round h p X V)).1]
  intro V X
  linarith only [(abs_le.mp (s.round h p X V)).2]

end Melt
end HH

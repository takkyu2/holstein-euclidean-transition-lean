module

public import Holstein.FlipForce
public import Holstein.FlipCorrelation

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Flip

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L}
    {k : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U : Glow.Field d L → ℝ} {V : Finset (Sites d L) → Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}
variable {C Z : Finset (Sites d L)} {p o : List (Finset (Sites d L))}
    {σ : Roads d L → Bool} {a₀ : Token d L}
variable {s₀ : Sample d L} {f g : Sample d L → ℝ≥0∞}
variable {W W₁ W₂ : Pack d L}

theorem Scene.response (r : Scene b k C G U V) (p : Probe k D) :
    tilt k D * (bare k U G 1 D + bare k U G 1 (-D)) ≤
      2*bare k U G 1 0 + 6*(lengthSq D * bare k U G 1 0 +
        weighted D (reward b k C G V)) := by
  let f := atom k U G 1
  let w := Flip.fine b k C G U V
  have a : (∑' t, tilt k D * (f D t+f (-D) t)) ≤
      ∑' t, (2*f 0 t+6*(lengthSq D*f 0 t + weighted D (fun x => w x t))) := by
    refine each r.par C id (fun _ _ i => i) ?_ ?_
    · intro t u
      simp [f,atom_zero u]
    intro t g p' Y y
    obtain ⟨l,s,rfl⟩ := r.family y g
    simp only [id_eq,orbit_mul,orbit_add,orbit_weighted]
    exact force r s p
  simp only [tsum_add,ENNReal.tsum_mul_left,sum_weighted] at a
  exact a.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (weighted_mono D r.fine) _) bot_le) _)

end Flip
end HH

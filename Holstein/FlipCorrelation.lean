module

public import Holstein.FlipAngle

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

theorem Scene.correlation (r : Scene b k C G U V) (e : reads x y F) (h : ‖F‖ ≤ 30) :
    bare k U G (Wave.defect F) 0 ≤
      blur b k * bare k U G 1 0 + 2*(reward b k C G V x + reward b k C G V y) := by
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add (r.fine x) (r.fine y)) bot_le) _)
  rw [bare,bare,← tsum_add,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← tsum_add]
  refine each r.par C id (fun _ _ i => i) (fun s w => by rw [atom_zero w];exact bot_le) ?_
  intro t g p Y f
  obtain ⟨l,s,rfl⟩ := r.family f g
  simp only [id_eq,orbit_add,orbit_mul]
  exact angle r s e h

end Flip
end HH

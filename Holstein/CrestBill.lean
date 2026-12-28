module

public import Holstein.CrestLine

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Crest

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea Melt
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {r₀ : Roads d L → Mode} {R : Glow.Field d L → ℝ}
variable {Y Z : Finset (Sites d L)} {p : Roads d L → Mode}

theorem Frame.amount (f : Frame b τ R M I) (x : Sites d L) :
    Sea.average (fun G => surcharge b τ R M I G x) ≤
      Melt.constant τ I * (bill b M x * thermal τ R I 1 0) := by
  let g := fun C G => (2:ℝ≥0∞)^(foot C).card * bundle τ R I C 1 0 G
  let r := fun C G => Flip.price b M x C * g C G
  have h (C) : Measurable (g C) := measurable_const.mul (f.meas C 0)
  have v (C) : Measurable (r C) := measurable_const.mul (h C)
  refine (join (univ.erase ∅) v).trans_le ?_
  rw [bill,sum_mul,mul_sum]
  refine sum_le_sum fun C t => ?_
  have a : Sea.average (r C) = Flip.price b M x C *
      (2^(foot C).card * Sea.average (bundle τ R I C 1 0)) := by
    rw [show r C = fun G => Flip.price b M x C * g C G from rfl,Crest.scale (h C)]
    exact congrArg _ (Crest.scale (f.meas C 0) _)
  rw [a]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (f.refund C) bot_le) bot_le).trans ?_
  rw [← mul_assoc (2^_),← mul_assoc (Flip.price ..)]
  exact (mul_le_mul_of_nonneg_right (fees f.high b M x (mem_erase.mp t).1)
    bot_le).trans_eq (mul_left_comm ..)

end Crest
end HH

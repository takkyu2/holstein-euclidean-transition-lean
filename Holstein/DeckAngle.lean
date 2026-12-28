module

public import Holstein.DeckIndep
public import Holstein.DeckEndpoint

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
variable {R : Glow.Field d L → ℝ} {r w : Sites d L → ℝ≥0∞} {c t₀ j₀ : ℝ≥0∞}
variable (f : Panel b τ R M C A B)
include f

omit f [NeZero L] in
theorem bill_le (k : ℝ) (b : ℕ) (M C : Finset (Sites d L)) (x : Sites d L) :
    Crest.bill b M x ≤ risk b k M C x :=
  (le_mul_of_one_le_left bot_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (le_add_right le_rfl)

theorem Panel.strength : 6 ≤ Arc.strength τ := by
  linarith only [f.frame.rule.cool.large]

theorem Panel.pay (h : x ∈ C) : 1 ≤ risk b (Arc.strength τ) M C x := by
  rw [risk,fine,ite_eq_left h]
  exact le_add_left ((show (1:ℝ≥0∞) = ENNReal.ofReal 1 by simp).trans_le
    (ENNReal.ofReal_le_ofReal (by linarith only [f.strength])))

theorem Panel.endpoints (t : reads x y F) (g : ‖F‖ ≤ 30) :
    total τ R A (Wave.defect F) 0 ≤ Rail.blur b (Arc.strength τ)*total τ R A 1 0 +
      2*(risk b (Arc.strength τ) M C x * total τ R A 1 0 +
        risk b (Arc.strength τ) M C y * total τ R A 1 0) := by
  by_cases i : x ∈ C
  · refine (angle_bound f.frame.smooth.cont ..).trans (le_add_left ?_)
    exact mul_le_mul_of_nonneg_left (le_add_right (le_mul_of_one_le_left bot_le (f.pay i))) bot_le
  by_cases j : y ∈ C
  · refine (angle_bound f.frame.smooth.cont ..).trans (le_add_left ?_)
    exact mul_le_mul_of_nonneg_left (le_add_left (le_mul_of_one_le_left bot_le (f.pay j))) bot_le
  have y' := f.law.angle t g
  rw [f.split (Wave.defect_cont _) (angle_idle t i j),f.full] at y'
  apply (ENNReal.mul_le_mul_iff_left (mass_nz τ B 0) (mass_fin τ B 0)).mp
  refine y'.trans ?_
  simp only [add_mul,mul_assoc]
  gcongr <;> exact bill_le ..

end Deck
end HH

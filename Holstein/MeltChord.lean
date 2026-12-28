module

public import Holstein.MeltRule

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

theorem Rule.well_chord (h : Rule b τ) (r : Mode) (x v : ℝ) :
    |Wave.chord (well τ r) x v - Arc.strength τ*v^2| ≤ 3/128*Arc.strength τ*v^2 := by
  obtain ⟨a,t⟩ := abs_le.mp (h.cap x v r)
  obtain ⟨i,j⟩ := Arc.solid_chord h.pos x v
  have p := mul_nonneg h.cool.pos.le (sq_nonneg v)
  unfold Wave.chord well quad
  by_cases g : r = dry
  · simp only [ite_eq_left g]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  simp only [ite_eq_right g]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Smooth.round (s : Smooth k M R) (h : Rule b τ) (p : Roads d L → Mode)
    (X V : Glow.Field d L) :
    |Wave.chord (energy τ R p) X V - Arc.strength τ*‖V‖^2| ≤ Arc.strength τ/32*‖V‖^2 := by
  have a := (abs_sum_le_sum_abs (fun i => Wave.chord (well τ (p i)) (X i) (V i) -
    Arc.strength τ*(V i)^2) univ).trans
      (sum_le_sum fun i _ => h.well_chord (p i) (X i) (V i))
  have q : ∑ i, (V i)^2 = ‖V‖^2 := by simp [EuclideanSpace.norm_sq_eq]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,q] at a
  have j : Wave.chord (energy τ R p) X V =
      Wave.chord R X V + ∑ i, Wave.chord (well τ (p i)) (X i) (V i) := by
    simp only [Wave.chord,energy,PiLp.add_apply,PiLp.sub_apply,sum_sub_distrib,sum_add_distrib,← mul_sum]
    ring
  rw [j,add_sub_assoc]
  refine (abs_add_le ..).trans ((add_le_add (s.chord _ _) a).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right h.cool.large (sq_nonneg ‖V‖),sq_nonneg ‖V‖]

end Melt
end HH

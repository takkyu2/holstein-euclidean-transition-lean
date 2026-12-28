module

public import Holstein.RailDefect

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Rail

open scoped ENNReal
open Period Z8 Wave Glow Grove Trunk Globe
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L} {i j : Fin d}
    {a r k s t : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}

def blur (b : ℕ) (k : ℝ) := ENNReal.ofReal (3840/k) + 2*pos (7-Trunk.rate b)

theorem probe_zero (k : ℝ) (d L : ℕ) : Probe k (0 : Glow.Field d L) := by
  simp [Probe]

theorem Ready.visible (r : Ready b k δ U l Y) (h : reads x y F) (f : ‖F‖ ≤ 30)
    (g : ∀ a ∈ l, outer a.n ≤ sep x a.z ∧ outer a.n ≤ sep y a.z) :
    allWind k U (Wave.defect F) 0 l 0 0 ≤ blur b k * allWind k U 1 0 l 0 0 := by
  have k₀ := r.par.toCool.large
  obtain ⟨_,_,_,j⟩ := r.plan.evaluate r.seed (by have := r.par.min;omega) r.par.max k₀
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (main_le ..) bot_le)
  have t := tail_sum r (probe_zero k d L)
  simp only [allWind,zero_add]
  rw [isolate,blur,add_mul,mul_assoc]
  refine add_le_add ?_ (le_trans ?_ (mul_le_mul_of_nonneg_left t bot_le))
  · have v : Loop.lift (Loop.seam L (0 : Fin d → ℤ)) = 0 := by
      ext ⟨z,i⟩;simp [Loop.lift_val,Loop.seam]
    rw [v]
    exact j.visible k₀ h f g
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w => ?_
  by_cases e : w=0
  · simp [e]
  simpa only [ite_eq_right e] using corner_angle k U 0 l F w

end Rail
end HH

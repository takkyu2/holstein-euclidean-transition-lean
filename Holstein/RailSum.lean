module

public import Holstein.RailBalance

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

theorem Ready.sum (r : Ready b k δ U l Y) (e : J ∈ spanOn (foot Y))
    (f : ∀ x ∉ Y, ∀ i j, Glow.curl H x i j = 0) (D : Glow.Field d L) :
    tilt k D * (allWind k U 1 D l H J + allWind k U 1 (-D) l H J) ≤
      2*allWind k U 1 0 l H J + fuel δ l D *
        (total k U D l H J + total k U (-D) l H J) := by
  have g (w : Fin d → ℤ) (x) (t : x ∉ Y) (i j) : Glow.curl (H+wind L w) x i j = 0 := by
    have h := f x t i j
    have a := wind_curl w x i j
    simp only [Glow.curl,PiLp.add_apply] at h a ⊢
    linarith only [h,a]
  simp only [all_main,total,← tsum_add,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum (fun w => r.ratio e (g w) D)

theorem Ready.no_left (r : Ready b k δ U l ∅) (p : Probe k D) :
    tilt k D * (allWind k U 1 D l 0 0 + allWind k U 1 (-D) l 0 0) ≤
      2*allWind k U 1 0 l 0 0 + 6*fuel δ l D*allWind k U 1 0 l 0 0 := by
  have t := r.sum (H:=0) (Submodule.zero_mem _)
    (by intros;simp [Glow.curl]) D
  refine t.trans (add_le_add_right ?_ _)
  have v := add_le_add (r.light p) (r.light p.neg)
  refine (mul_le_mul_of_nonneg_left v bot_le).trans ?_
  rw [← add_mul,← mul_assoc,mul_comm (fuel ..)]
  norm_num
  exact mul_le_mul_of_nonneg_left (main_le ..) bot_le

end Rail
end HH

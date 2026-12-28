module

public import Holstein.ColorOutside

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}
variable {d N L : ℕ} [NeZero L] [NeZero N]
variable {E : Correction d N L} {u v : ℝ}
variable (p : Meeting c H x y s)
open scoped Classical
open Gas Web
variable {t r : Z8.Box d L}

theorem far_minority (m : 2 ≤ d) (hc : 1000000 ≤ c)
    (a : Small c E) (g : u ∈ zone (32*c)) (h : v ∈ zone (32*c))
    (b : Favor p E u v) (s : 1 ≤ (L:ℝ)*|v-u|) :
    (law p E v).prob (fun z => size (Z8.Box d L)/2 ≤ excess (v-u) z) ≤ exp (-(L:ℝ)/4) := by
  have k : 5*tolerance c+1/4 ≤ 1/2 := by linarith [(allowed hc).2]
  have w := mul_le_mul_of_nonneg_left k (size_pos (Z8.Box d L)).le
  rw [← mul_div_assoc,mul_one] at w
  refine ((law p E v).prob_mono
    (fun _ _ t => w.trans t)).trans ((exponential_tail p a g h b (1/4)).trans ?_)
  rw [exp_le_exp]
  have y := mul_le_mul (shape_growth (L:=L) m) s (by norm_num)
    (div_nonneg (size_pos _).le (Nat.cast_nonneg _))
  rw [← mul_assoc,div_mul_cancel₀ _ (show (L:ℝ) ≠ 0 by exact_mod_cast NeZero.ne L)] at y
  linarith only [y]

theorem selected_tail (m : 2 ≤ d) (w : d ≤ 3) (hc : 1000000 ≤ c)
    (a : Small c E) (g : u ∈ zone (32*c)) (h : v ∈ zone (32*c))
    (b : Favor p E u v) (s : 1 ≤ (L:ℝ)*|v-u|)
    (l : (ensemble p E v).Lane (openBox d L) t r) :
    (law p E v).prob (fun z => ¬ limited p E u v t z) ≤ 2 * exp (-(L:ℝ)/4) := by
  rw [two_mul]
  refine ((law p E v).either_event (outside p m l)).trans
    (add_le_add (far_minority p m hc a g h b s) ?_)
  refine ((ensemble p E v).rare_cover rfl w t (plate_sparse p m w hc a h u)).trans ?_
  rw [exp_le_exp]
  linarith [shape_growth (L:=L) m]

end Tri
end HH

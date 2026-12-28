module

public import Holstein.Fields

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


def rate (X : Type) [Fintype X] (c : ℝ) := loss X + (8/c) / √(size X)

theorem log_rank {m : ℝ} (hm : 0 < m) : log (m + 1) ≤ 2 * √m := by
  have a := log_le_sub_one_of_pos (sqrt_pos.mpr (show 0 < m + 1 by linarith))
  rw [log_sqrt (by linarith)] at a
  have g : √(m+1) ≤ √m + 1 := sqrt_le_iff.mpr
    ⟨by positivity,by nlinarith [sq_sqrt hm.le,sqrt_nonneg m]⟩
  linarith

theorem size_limit : Tendsto (fun m : ℕ => size (Fin m)) atTop atTop := by
  simpa only [size,Fintype.card_fin] using (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem rate_limit (c : ℝ) : Tendsto (fun m : ℕ => rate (Fin m) c) atTop (𝓝 0) := by
  have t := tendsto_sqrt_atTop.comp size_limit
  simpa only [add_zero,Function.comp_apply,rate,loss] using (((t.const_div_atTop 4).add
    (size_limit.const_div_atTop 4)).add (t.const_div_atTop (8/c)))

variable {X : Type} [Fintype X] [DecidableEq X]


variable [Nonempty X] {c h k : ℝ} {A B : Cell.Spin}

theorem ranked (X : Type) [Fintype X] [Nonempty X] (hc : 0 < c) :
    c * size X * loss X + 4 * log (size X + 1) ≤ c * size X * rate X c := by
  have p := size_pos X
  rw [rate,mul_add]
  apply add_le_add le_rfl
  have e : c * size X * (8/c / √(size X)) = 8 * √(size X) := by
    field_simp
    nlinarith [sq_sqrt p.le]
  rw [e]
  linarith [log_rank p]

theorem estimate_moving (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (hc : 0 < c) (h k f : ℝ) :
    pressure X c h / (c * size X) + gibbs c h (defect (X:=X) c k f) ≤
    Δ - f + rate X c + 2 * |h-k| := by
  have p := mul_pos hc (size_pos X)
  have q := cell_estimate X hc h f
  have t : pressure X c h / (c * size X) ≤
      Δ - f + rate X c - gibbs c h (defect (X:=X) c h f) := by
    rw [div_le_iff₀ p]
    linarith only [q,ranked X hc]
  linarith only [t,defect_shift X c h k f]

theorem lower_moving (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (hc : 0 < c) (h k : ℝ) (v : Cell.Valid A) (w : Cell.Valid B) :
    Δ - Cell.freeCell Δ c k A B - 2 * |h-k| ≤ pressure X c h / (c * size X) := by
  rw [le_div_iff₀ (mul_pos hc (size_pos X)),mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith [shift_cost v w c h k])
    (mul_pos hc (size_pos X)).le) (cell_lower X hc h v w)

theorem quantitative (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (hc : 0 < c) (h : ℝ) (v : Cell.Valid A) (w : Cell.Valid B) (k : ℝ) :
    gibbs c h (defect (X:=X) c k (Cell.freeCell Δ c k A B)) ≤ rate X c + 4 * |h-k| := by
  linarith only [estimate_moving X hc h k (Cell.freeCell Δ c k A B),
    lower_moving X hc h k v w]

end Macro
end HH

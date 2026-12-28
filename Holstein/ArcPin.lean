module

public import Holstein.ArcSandwich

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem split_pit (τ x y : ℝ) (n : ℕ) :
    boltz (pit τ x n) y =
      boltz (pit τ x 0) y * exp (-((n:ℝ)*(τ^2*wall y))) := by
  rw [boltz,boltz,← Real.exp_add,pit,pit,lock,lock,Nat.cast_zero];ring_nf

theorem pin (ht : 0 < τ) (x y : ℝ) :
    Tendsto (fun n : ℕ => boltz (pit τ x n) y) atTop (𝓝 (inside.indicator (fibre τ x) y)) := by
  by_cases h : y ∈ inside
  · rw [Set.indicator_of_mem h]
    have w : wall y = 0 := by
      rw [wall,rise,max_eq_right (sub_nonpos.mpr (abs_le.mpr h))]
      norm_num
    have p (n : ℕ) : boltz (pit τ x n) y = fibre τ x y := by
      rw [boltz,pit,lock,w,fibre,heat,← exp_add]
      ring_nf
    simp_rw [p]
    exact tendsto_const_nhds
  rw [Set.indicator_of_notMem h]
  have i : radius < |y| := lt_of_not_ge fun l => h (abs_le.mp l)
  have j : 0 < wall y := pow_pos ((sub_pos.mpr i).trans_le (rise_dom y)) 2
  have r : Tendsto (fun n : ℕ => (n:ℝ)*(τ^2*wall y)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have t := (Real.tendsto_exp_neg_atTop_nhds_zero.comp r).const_mul (boltz (pit τ x 0) y)
  rw [mul_zero] at t
  exact t.congr fun n => (split_pit τ x y n).symm

end Arc
end HH

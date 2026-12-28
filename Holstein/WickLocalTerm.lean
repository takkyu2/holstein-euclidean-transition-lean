module

public import Holstein.WickTerm

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wick

open Period Gas Shard Glow
variable {d L n : ℕ} [NeZero L] {v : d ≤ 3}
    {C A B Q M : Finset (Sites d L)} {x y z : Sites d L}
    {F D U V : Glow.Field d L} {e : Roads d L} {s h : ℝ}
    {P : Glow.Field d L →+ ℝ}
variable {p : ℝ} {w : (Roads d L → ℝ) → Finset (Sites d L) → ℝ}
    {k : ℝ} {Y : Finset (Sites d L)} {l : List (Grove.Token d L)}
    {I T : Finset (Roads d L)}
variable (a : Good v C) (f : Faithful v p w)
include a f

theorem Faithful.lip (F D : Glow.Field d L) :
    |term p w C (F+D) - term p w C F| ≤ ∑ e ∈ incident C, |D e| :=
  f.first a F (sum_nonneg fun _ _ => abs_nonneg _) fun _ e =>
    single_le_sum (f:=fun i => |D i|) (fun _ _ => abs_nonneg _) e

theorem Faithful.chord (F D : Glow.Field d L) :
    |Wave.chord (term p w C) F D| ≤ ∑ e ∈ incident C, D e^2 := by
  have t : 0 ≤ ∑ e ∈ incident C, D e^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sq_sqrt t]
  exact f.second a F (Real.sqrt_nonneg _) fun i e => Real.le_sqrt (abs_nonneg _) t |>.mpr
    (by rw [sq_abs];exact single_le_sum (f:=fun j => D j^2) (fun _ _ => sq_nonneg _) e)

theorem Faithful.cont : Continuous (term p w C) := by
  refine (LipschitzWith.of_dist_le_mul (K:=1) ?_).continuous
  intro x y
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul]
  have t : close C (x-y) ‖x-y‖ := by
    intro e _
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs,EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    exact single_le_sum (f:=fun j => (x-y) j^2) (fun _ _ => sq_nonneg _) (mem_univ e)
  simpa only [add_sub_cancel] using f.first a y (norm_nonneg _) t

theorem Faithful.near : Globe.Near (incident C) 0 (term p w C) := by
  intro x u h
  have b : close C u 0 := fun i t => by rw [Globe.off_iff.mp h i t,abs_zero]
  simpa only [Pi.zero_apply,sub_zero] using sub_eq_zero.mp
    (abs_nonpos_iff.mp (f.first a x le_rfl b))

end Wick
end HH

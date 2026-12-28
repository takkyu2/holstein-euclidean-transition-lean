module

public import Holstein.WickBill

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

theorem Faithful.first (F : Glow.Field d L) (u : 0 ≤ h) (b : close C D h) :
    |term p w C (F+D) - term p w C F| ≤ h := by
  refine ((f.regular a).move (mul_nonneg (range_pos C).le u) (a.advance F u b)).trans ?_
  rw [← mul_assoc]
  have t := Net.dilute_pos
  have j := mul_le_mul_of_nonneg_left (range_one C) (range_pos C).le
  have l : rangeCost C ≤ rangeCost C^2 := by linarith only [j]
  have v : 12*Net.dilute^C.card * rangeCost C ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left l (by positivity)).trans ?_
    linarith only [cost a.filled,show 0 ≤ Net.dilute^C.card*rangeCost C^2 by positivity]
  exact mul_le_of_le_one_left u v

theorem Faithful.second (F : Glow.Field d L) (u : 0 ≤ h) (b : close C D h) :
    |Wave.chord (term p w C) F D| ≤ h^2 := by
  refine ((f.regular a).uneven (z:=warp C (F-D)) (mul_nonneg (range_pos C).le u)
    (a.advance F u b) (a.bend F u b)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) (cost a.filled)

theorem Faithful.cyclic : Melt.cyclic (term p w C) := by
  intro F u
  obtain ⟨n,r⟩ := a.gauge F u
  simp only [term,costAt,Prism.bill,f.spin _ _ _ n r]

omit a in
theorem Faithful.even : Wave.Twin (term p w C) (term p w C) := by
  intro F;simp only [term,costAt,Prism.bill,warp_neg,f.flip]

end Wick
end HH

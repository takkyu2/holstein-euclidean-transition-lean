module

public import Holstein.RingDistance
public import Holstein.OppositeDecay

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix Heat Flow

open Tri Wall.Model
variable {d L : ℕ} [NeZero L]

theorem slow_sep (h : 3 ≤ L) (y : Box d L) : Slow d L (fun x => sep x y) := by
  constructor
  · intro i v t
    obtain ⟨k,_,rfl⟩ := mem_image.mp t
    obtain ⟨w,r⟩ := sep_step h i y k
    have a : (sep (i+delta k true) y:ℝ) ≤ sep i y+1 := by exact_mod_cast w
    have b : (sep i y:ℝ) ≤ sep (i+delta k true) y+1 := by exact_mod_cast r
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro i j
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (sep_bound i y))

theorem fade_sep (i j : Box d L) :
    fading L (sep i j - (sep j j:ℝ)) ≤ 3 * exp (-(sep i j:ℝ)/4) := by
  rw [fading,sep_self,Nat.cast_zero,sub_zero]
  have l : (sep i j:ℝ) ≤ L := by exact_mod_cast sep_bound i j
  have m : exp (-(L:ℝ)/4) ≤ exp (-(sep i j:ℝ)/4) := exp_le_exp.mpr (by linarith)
  have z : exp (-(sep i j:ℝ)) ≤ exp (-(sep i j:ℝ)/4) := exp_le_exp.mpr
    (by linarith [Nat.cast_nonneg (α:=ℝ) (sep i j)])
  linarith

end Z8
end HH

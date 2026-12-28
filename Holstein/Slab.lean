module

public import Holstein.BlockCuts
public import Holstein.BlockLaw

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

open Z8
variable {d l L N : ℕ} [NeZero l] [NeZero L] {S : Type}
variable {c H x y : ℝ} {s : Cell.Spin}
variable (p : Meeting c H x y s) (u : ℝ)

def pureCell (d N L : ℕ) [NeZero L] := ensemble p (0 : Correction d N L) u

theorem seam_step (e : l ≤ L) (h : 3 ≤ l) (z : Config d N l) (w : Z8.Box d l) :
    (pureCell p u d N l).siteReturn (shiftSite w z) ≤
      (pureCell p u d N L).siteReturn (shiftSite (into d e w) (fill e z)) +
      ∑ i : Fin d, if w i = -1 then 32*c else 0 := by
  have i (j : Fin d) :
      (pureCell p u d N L).cost (z w) (fill e z (into d e w + delta j true)) ≤
      (pureCell p u d N l).cost (z w) (z (w + delta j true)) +
      if w j = -1 then 32*c else 0 := by
    by_cases t : w j = -1
    · rw [ite_eq_left t]
      exact (cost_limit p _ _ _).trans (le_add_of_nonneg_left (cost_nn p _ _ _))
    · rw [ite_eq_right t,add_zero,← straight e h w j t,fill_in]
      exact le_rfl
  have r := sum_le_sum (s:=univ) (fun j _ => i j)
  rw [sum_add_distrib] at r
  have f : (pureCell p u d N l).site (shiftSite w z) =
      (pureCell p u d N L).site (shiftSite (into d e w) (fill e z)) := by
    simp [pureCell,ensemble,shiftSite,fill_in]
  unfold siteReturn
  rw [f,show (pureCell p u d N l).dirs = axes d l from rfl,
    show (pureCell p u d N L).dirs = axes d L from rfl,axis_sum h,axis_sum (h.trans e)]
  simp only [shiftSite,add_zero,fill_in]
  linarith only [r]

theorem slab_energy (e : l ≤ L) (h : 3 ≤ l) (z : Config d N l) :
    (pureCell p u d N l).energy univ z ≤ (pureCell p u d N L).energy (block d e) (fill e z) +
      d * (size (Z8.Box d l)*(32*c)/l) := by
  rw [Model.full_energy]
  refine (sum_le_sum (s:=univ) fun w _ => seam_step p u e h z w).trans ?_
  rw [sum_add_distrib,sum_comm (s:=univ) (t:=univ)]
  refine add_le_add ?_ ?_
  · simpa only [block,sum_map] using (pureCell p u d N L).pay_le (block d e) (fill e z)
  · simp only [corners,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,le_refl]

end Tri
end HH

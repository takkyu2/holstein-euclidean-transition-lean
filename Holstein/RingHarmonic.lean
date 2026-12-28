module

public import Holstein.RingShell

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix Heat Flow

variable {d m L K R : ℕ} [NeZero m] [NeZero L] {β t μ u : ℝ}


theorem harmonic_upper (R : ℕ) :
    ∑ r ∈ range (R+1), 1/((r:ℝ)+1) ≤ 1+log ((R:ℝ)+1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have p := log_le_sub_one_of_pos (show (0:ℝ) < ((R:ℝ)+1) / ((R:ℝ)+1+1) by positivity)
    rw [log_div (by positivity) (by positivity)] at p
    have y : ((R:ℝ)+1)/((R:ℝ)+1+1)-1 = -(1/((R:ℝ)+1+1)) := by field_simp;ring
    rw [y] at p
    rw [sum_range_succ,Nat.cast_succ]
    linarith

omit [NeZero L] in
theorem ring_sum (x : Box 2 L) (R : ℕ) (f : ℕ → ℝ) :
    ∑ y, (if sep y x ≤ R then f (sep y x) else 0) =
      ∑ r ∈ range (R+1), (shell x r).card * f r := by
  rw [← sum_filter]
  let D := univ.filter fun y => sep y x ≤ R
  have p : ∀ y ∈ D, sep y x ∈ range (R+1) :=
    fun y t => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp t).2)
  rw [← sum_fiberwise_of_maps_to (g:=fun y => sep y x) p]
  refine sum_congr rfl fun r h => ?_
  have t : D.filter (fun y => sep y x = r) = shell x r := by
    ext y
    simp only [D,shell,mem_filter,mem_univ,true_and]
    have := mem_range.mp h
    omega
  rw [t]
  refine (sum_congr rfl (g:=fun _ => f r) (fun _ a => congrArg f (mem_filter.mp a).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  rfl

end Z8
end HH

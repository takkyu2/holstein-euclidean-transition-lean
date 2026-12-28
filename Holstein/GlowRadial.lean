module

public import Holstein.WardRamp
public import Holstein.WaveCollect

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Glow

open Period Z8

variable {d L R r : ℕ} {x y z : Sites d L} {i j : Fin d}

def axis (x y : Sites d L) (i : Fin d) := Ward.ramp (x i-y i)
def radial (x y : Sites d L) := ∑ i, (axis x y i)^2

theorem abs_axis (x y : Sites d L) (i : Fin d) :
    |axis x y i| = (wrap (x i-y i) : ℝ) := by
  unfold axis
  generalize x i - y i = q
  unfold Ward.ramp wrap
  split
  · next h => rw [abs_of_nonneg (Nat.cast_nonneg _),min_eq_left (by omega)]
  next h =>
    rw [min_eq_right (by omega),abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr
      (Fin.isLt q).le)),Nat.cast_sub (Fin.isLt q).le]
    ring

theorem axis_le (x y : Sites d L) (i : Fin d) :
    |axis x y i| ≤ (sep x y:ℝ) := by
  rw [abs_axis,Nat.cast_le]
  exact le_sup (f:=fun i => wrap (x i - y i)) (mem_univ i)

theorem radial_le (x y : Sites d L) : radial x y ≤ d * (sep x y:ℝ)^2 := by
  have a (i : Fin d) : axis x y i ^ 2 ≤ (sep x y:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (axis_le x y i) 2
  simpa [radial] using sum_le_sum (s:=univ) (fun i _ => a i)

theorem sep_sq (x y : Sites d L) : (sep x y:ℝ)^2 ≤ radial x y := by
  by_cases p : Nonempty (Fin d)
  · obtain ⟨i,_,h⟩ := exists_mem_eq_sup (univ : Finset (Fin d)) univ_nonempty
      (fun a => wrap (x a - y a))
    rw [sep,h,← abs_axis,sq_abs]
    exact single_le_sum (f:=fun j => (axis x y j)^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  have : IsEmpty (Fin d) := not_nonempty_iff.mp p
  simp [sep,radial]

end Glow
end HH

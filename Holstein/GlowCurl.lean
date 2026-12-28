module

public import Holstein.GlowField

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Glow

open Period Z8
variable {d L R r : ℕ} [NeZero L] {x y z : Sites d L} {i j : Fin d}
variable {F : Field d L}

def curl (F : Field d L) (x : Sites d L) (i j : Fin d) :=
  F (x,i) + F (x+Period.shift i,j) - F (x,j) - F (x+Period.shift j,i)

theorem exact_zero (u : Sites d L → ℝ) (x : Sites d L) (i j : Fin d) :
    curl (grad u) x i j = 0 := by
  simp only [curl,grad_eval]
  rw [add_right_comm x (Period.shift i)];ring

theorem circulate (F : Field d L) (x : Sites d L) (i j : Fin d) :
    pair (fun y => F (y,i)) x j =
      (F (x+Period.shift i,j)-F (x+Period.shift i-Period.shift j,j)) -
      (F (x,j)-F (x-Period.shift j,j)) -
      curl F x i j + curl F (x-Period.shift j) i j := by
  simp only [pair,curl,sub_add_cancel,sub_add_eq_add_sub]
  ring

theorem harmonic (g : ∀ y, sep y z ≤ r+1 → div F y = 0)
    (c : ∀ y, sep y z ≤ r+1 → ∀ i j, curl F y i j = 0)
    (h : 3 ≤ L) (p : sep x z ≤ r) (i : Fin d) :
    lap (fun y => F (y,i)) x = 0 := by
  have b (j : Fin d) : sep (x-Period.shift j) z ≤ r+1 := by
    have a := (sep_step h (x-Period.shift j) z j).2
    change sep (x-Period.shift j) z ≤ sep (x-Period.shift j+Period.shift j) z+1 at a
    rw [sub_add_cancel] at a
    omega
  have a : sep (x+Period.shift i) z ≤ r+1 :=
    (sep_step h x z i).1.trans (Nat.add_le_add_right p _)
  have k := Nat.le_succ_of_le p
  simp only [lap,circulate,c x k,c _ (b _),sub_zero,add_zero]
  rw [sum_sub_distrib,← div,← div,g x k,g _ a,sub_self]

end Glow
end HH

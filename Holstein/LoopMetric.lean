module

public import Holstein.LoopRegion

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}

omit [NeZero L] in
theorem short (u v : Fin L) : wrap (u+v) ≤ wrap u+wrap v := by
  rw [wrap,wrap,wrap,Fin.val_add]
  by_cases h : u.val+v.val < L
  · rw [Nat.mod_eq_of_lt h];omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem opposite (u : Fin L) : wrap (-u) = wrap u := by
  have p := congrArg Fin.val (neg_add_cancel u)
  rw [Fin.val_add,Fin.val_zero] at p
  unfold wrap
  by_cases h : (-u).val+u.val < L
  · rw [Nat.mod_eq_of_lt h] at p;omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at p
  omega

omit [NeZero L] in
theorem dist_axis (x y : Sites d L) (i : Fin d) : wrap (x i-y i) ≤ sep x y :=
  le_sup (f:=fun j => wrap (x j-y j)) (mem_univ i)

theorem triangle (x y z : Sites d L) : sep x z ≤ sep x y + sep y z := by
  apply Finset.sup_le
  intro i _
  have w := (short _ _).trans (Nat.add_le_add (dist_axis x y i) (dist_axis y z i))
  rwa [sub_add_sub_cancel] at w

theorem reverse (x y : Sites d L) : sep x y = sep y x := by
  have h (i : Fin d) : wrap (x i-y i) = wrap (y i-x i) := by
    rw [← opposite,neg_sub]
  simp only [sep,h]

theorem apart (h : sep x y = 0) : x = y := by
  funext i
  have u := dist_axis x y i
  rw [h,wrap] at u
  exact sub_eq_zero.mp (Fin.ext (show (x i-y i).val = 0 by omega))

end Loop
end HH

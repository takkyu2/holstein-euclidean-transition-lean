module

public import Holstein.GlowRadial

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Glow

open Period Z8
variable {d L R r : ℕ} [NeZero L] {x y z : Sites d L} {i j : Fin d}

theorem small_step (h : 4 ≤ L) (p : 4*(sep x y+1) < L) (i : Fin d) :
    axis (x+Period.shift i) y i = axis x y i + 1 := by
  have u : wrap ((x i-y i)+1) ≤ sep x y + 1 :=
    (wrap_step (by omega) _).1.trans (Nat.add_le_add_right
      (le_sup (f:=fun a => wrap (x a-y a)) (mem_univ i)) _)
  have r := (Ward.kink h (x i-y i)).resolve_right (fun t => by omega)
  simp only [axis,Pi.add_apply,Period.shift,delta,Pi.single_eq_same,↓reduceIte,add_sub_right_comm]
  linarith only [r]

theorem small_back (h : 4 ≤ L) (p : 4*(sep x y+1) < L) (i : Fin d) :
    axis (x-Period.shift i) y i = axis x y i - 1 := by
  have u : wrap ((x i-y i-1)+1) ≤ sep x y := by
    rw [sub_add_cancel]
    exact le_sup (f:=fun a => wrap (x a-y a)) (mem_univ i)
  have r := (Ward.kink h (x i-y i-1)).resolve_right (fun t => by omega)
  rw [sub_add_cancel] at r
  simp only [axis,Pi.sub_apply,Period.shift,delta,Pi.single_eq_same,↓reduceIte]
  rw [sub_right_comm]
  linarith only [r]

theorem radial_step (h : 4 ≤ L) (p : 4*(sep x y+1) < L) (i : Fin d) :
    radial (x+Period.shift i) y - radial x y = 2*axis x y i + 1 := by
  rw [radial,radial,← sum_sub_distrib,sum_eq_single i]
  · rw [small_step h p];ring
  · intro j _ e
    simp [axis,Period.shift,delta,Pi.single_eq_of_ne e]
  simp

theorem radial_back (h : 4 ≤ L) (p : 4*(sep x y+1) < L) (i : Fin d) :
    radial (x-Period.shift i) y - radial x y = -2*axis x y i + 1 := by
  rw [radial,radial,← sum_sub_distrib,sum_eq_single i]
  · rw [small_back h p];ring
  · intro j _ e
    simp [axis,Period.shift,delta,Pi.single_eq_of_ne e]
  simp

end Glow
end HH

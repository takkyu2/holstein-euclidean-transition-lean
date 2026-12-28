module

public import Holstein.TrunkStable

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r s D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L] {i j : Fin d} {F : Glow.Field d L} {q : Loop.Tile d L ℤ}

def plateau (z : Sites d L) (r : ℕ) (x : Sites d L) := min r (4*r-sep x z)
def annulus (z : Sites d L) (r : ℕ) :=
  univ.filter fun x => 3*r ≤ sep x z ∧ sep x z ≤ 4*r

omit [NeZero L] in
theorem in_ring : x ∈ annulus z r ↔ 3*r ≤ sep x z ∧ sep x z ≤ 4*r := by simp [annulus]

def slope (z : Sites d L) (r : ℕ) (i : Fin d) (x : Sites d L) : ℝ :=
  (plateau z r x:ℝ)-plateau z r (x-Period.shift i)

theorem nearby (h : 3 ≤ L) (x z : Sites d L) (i : Fin d) :
    sep (x-Period.shift i) z ≤ sep x z +1 ∧ sep x z ≤ sep (x-Period.shift i) z+1 := by
  have a : sep (x-Period.shift i+Period.shift i) z ≤ sep (x-Period.shift i) z+1 ∧
      sep (x-Period.shift i) z ≤ sep (x-Period.shift i+Period.shift i) z+1 :=
    sep_step h (x-Period.shift i) z i
  rw [sub_add_cancel] at a
  exact a.symm

theorem gentle (h : 3 ≤ L) (z : Sites d L) (r : ℕ) (i : Fin d) (x : Sites d L) :
    |slope z r i x| ≤ 1 := by
  have a := nearby h x z i
  rw [slope,abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add'];norm_cast;unfold plateau;omega
  rw [sub_le_iff_le_add'];norm_cast;unfold plateau;omega

theorem constant (h : 3 ≤ L) (i : Fin d) (t : x ∉ annulus z r) : slope z r i x = 0 := by
  have a := nearby h x z i
  rw [in_ring] at t
  rw [slope,sub_eq_zero,Nat.cast_inj]
  unfold plateau;omega

end Trunk
end HH

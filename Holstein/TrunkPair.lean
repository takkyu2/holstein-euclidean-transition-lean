module

public import Holstein.TrunkRamp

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

def energy (F : Glow.Field d L) (x : Sites d L) := ∑ i : Fin d, F (x,i)^2
def line (z : Sites d L) (r : ℕ) (F : Glow.Field d L) (i j : Fin d) :=
  ∑ x, slope z r i x * F (x,j)

omit [NeZero L] in
theorem energy_nn (F : Glow.Field d L) (x : Sites d L) : 0 ≤ energy F x :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [NeZero L] in
theorem energy_total (F : Glow.Field d L) : ∑ x, energy F x = ‖F‖^2 := by
  unfold energy
  rw [Glow.field_norm,sum_comm]

theorem adjoint (z : Sites d L) (r : ℕ) (F : Glow.Field d L) (i j : Fin d) :
    (∑ x, (plateau z r x:ℝ)*Glow.curl F x i j) = line z r F j i - line z r F i j := by
  simp only [Glow.curl,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,line,slope,sub_mul]
  rw [Glow.move (fun x => (plateau z r x:ℝ)) (fun x => F (x,j)) (Period.shift i),
      Glow.move (fun x => (plateau z r x:ℝ)) (fun x => F (x,i)) (Period.shift j)]
  ring

theorem line_square (h : 3 ≤ L) (z : Sites d L) (r : ℕ) (F : Glow.Field d L) (i j : Fin d) :
    line z r F i j ^2 ≤ (annulus z r).card * ∑ x ∈ annulus z r, energy F x := by
  have e : line z r F i j = ∑ x ∈ annulus z r, slope z r i x * F (x,j) := by
    exact (sum_subset (subset_univ _) (f:=fun x => slope z r i x * F (x,j))
      fun x _ a => by rw [constant h _ a,zero_mul]).symm
  rw [e]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · have s := sum_le_sum (s:=annulus z r) fun x _ =>
      pow_le_pow_left₀ (abs_nonneg _) (gentle h z r i x) 2
    simpa only [sq_abs,one_pow,sum_const,nsmul_eq_mul,mul_one] using s
  exact sum_le_sum fun x _ => single_le_sum (f:=fun k => F (x,k)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)

end Trunk
end HH

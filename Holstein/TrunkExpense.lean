module

public import Holstein.TrunkCirculation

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

theorem annulus_card (e : d = 2) (h : 0 < r) (z : Sites d L) :
    ((annulus z r).card:ℝ) ≤ 81*(r:ℝ)^2 := by
  have g : annulus z r ⊆ Loop.cube z (4*r) :=
    fun _ j => Loop.in_cube.mpr (in_ring.mp j).2
  have p := (card_le_card g).trans (Loop.cube_card ..)
  subst d
  have t := p.trans (Nat.pow_le_pow_left (by omega : 2*(4*r)+1 ≤ 9*r) 2)
  rw [mul_pow] at t
  exact_mod_cast t

theorem expense (h : 3 ≤ L) (t : Loop.encodes F q) (w : Loop.marks q ⊆ X)
    (a : z ∈ A) (f : diam A ≤ r) (g : isolated X A D) (e : 4*r < D)
    (v : 0 < r) (u : ¬neutral q A) :
    8 ≤ ∑ x ∈ annulus z r, 512*energy F x := by
  unfold neutral at u
  push Not at u
  obtain ⟨m,i,j,y⟩ := u
  have b := circulation t w a f g e y
  have c := line_square h z r F i j
  have p := line_square h z r F j i
  have k := mul_le_mul_of_nonneg_right (annulus_card m v z)
    (sum_nonneg (s:=annulus z r) fun x _ => energy_nn F x)
  rw [← mul_sum]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (r:ℝ)^2 by positivity)
  linarith only [b,c,p,k,sq_nonneg (line z r F j i+line z r F i j),sq_nonneg (r:ℝ)]

end Trunk
end HH

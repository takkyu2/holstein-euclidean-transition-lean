module

public import Holstein.WickWeb

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wick

open Period Gas Shard Glow
variable {d L n : ℕ} [NeZero L] {v : d ≤ 3}
    {C A B Q M : Finset (Sites d L)} {x y z : Sites d L}
    {F D U V : Glow.Field d L} {e : Roads d L} {s h : ℝ}
    {P : Glow.Field d L →+ ℝ}

def residual (C : Finset (Sites d L)) (e : Roads d L) := read e - arc C e

def warp (C : Finset (Sites d L)) (F : Glow.Field d L) (e : Roads d L) :=
  if e ∈ incident C then arc C e F + wrap (residual C e F) else 0

def rangeCost (C : Finset (Sites d L)) : ℝ := 10000*(C.card+1:ℝ)

omit [NeZero L] in
theorem range_pos (C : Finset (Sites d L)) : 0 < rangeCost C := by unfold rangeCost;positivity

theorem warp_neg (C : Finset (Sites d L)) (F : Glow.Field d L) : warp C (-F) = -warp C F := by
  ext i
  simp only [warp,Pi.neg_apply,map_neg,inverted]
  split <;> ring

variable (a : Good v C)
include a

theorem Good.height (b : e ∈ incident C) (u : 0 ≤ h) (k : close C F h) :
    |residual C e F| ≤ 3*(C.card+1:ℝ)*h := by
  refine (abs_sub (F e) (arc C e F)).trans ((add_le_add (k e b) (a.distance b u k)).trans ?_)
  linarith only [show 0 ≤ (C.card:ℝ)*h by positivity]

theorem Good.physical (f : Sites d L → ℝ) (u : 0 ≤ h) (k : close C D h)
    (t : 3*(C.card+1:ℝ)*h ≤ 1/2) (b : e ∈ incident C) :
    warp C (D + grad f) e = (D + grad f) e := by
  have g : residual C e (grad f) = 0 := sub_eq_zero.mpr (a.drop b f).symm
  rw [warp,ite_eq_left b,map_add (residual C e),g,add_zero,return_small ((a.height b u k).trans t),
    map_add,a.drop b]
  change _ + (D e - arc C e D) = D e + grad f e
  ring

end Wick
end HH

module

public import Holstein.SpreadDual

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Spread

open Period Z8 Loop
variable {L n : ℕ} [NeZero L] {z x y : Sites 2 L} {F : Glow.Field 2 L}
variable {q : Tile 2 L ℤ} {e : Sites 2 L → ℝ}

def corner (F : Glow.Field 2 L) : Glow.Field 2 L :=
  Glow.vec fun u => if u.2 = 0 then -F (u.1-Period.shift 1,1) else F (u.1-Period.shift 0,0)

theorem turn_div (F : Glow.Field 2 L) (x : Sites 2 L) :
    Glow.curl (corner F) x 0 1 = Glow.div F x := by
  simp [Glow.curl,corner,Glow.vec_eval,Glow.div,Fin.sum_univ_two]
  ring

theorem turn_norm (F : Glow.Field 2 L) : ‖corner F‖ = ‖F‖ := by
  have slide (i : Fin 2) : (∑ x : Sites 2 L, F (x-Period.shift i,i)^2) = ∑ x, F (x,i)^2 :=
    Fintype.sum_equiv (Equiv.subRight (Period.shift i)) _ _ fun _ => rfl
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [Glow.field_norm,Fin.sum_univ_two]
  simp [corner,Glow.vec_eval,slide,add_comm]

theorem turn_held (h : 3 ≤ L) {r : ℕ}
    (p : ∀ x i, r < sep x z → F (x,i) = 0) (x i) (t : r+1 < sep x z) :
    corner F (x,i) = 0 := by
  have e (j : Fin 2) : r < sep (x-Period.shift j) z := by
    have k := (sep_step h (x-Period.shift j) z j).1
    change sep (x-Period.shift j+Period.shift j) z ≤ sep (x-Period.shift j) z + 1 at k
    rw [sub_add_cancel] at k
    omega
  simp [corner,Glow.vec_eval,p _ 1 (e 1),p _ 0 (e 0)]

end Spread
end HH

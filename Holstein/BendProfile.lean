module

public import Holstein.BendPair

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bend

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join

open Period
variable {d L m K : ℕ} [NeZero L] [NeZero m] (h : 3 ≤ L)
    (F : Roads d L → ℝ)


def oneWay (x y : Sites d L) := ∑ j, if y = x + Period.shift j then F (x,j) else 0

def link (x y : Sites d L) := oneWay F x y - oneWay F y x

def attach (m : ℕ) (e : Edge (Z8.Index d m L)) := link F e.1.1 e.2.1

theorem stay (x : Sites d L) : link F x x = 0 := sub_self _

theorem back (x y : Sites d L) : link F y x = -link F x y := (neg_sub _ _).symm

include h in
theorem ahead (x : Sites d L) (j : Fin d) :
    link F x (x + Period.shift j) = F (x,j) := by
  have f : oneWay F x (x + Period.shift j) = F (x,j) := by
    rw [oneWay,sum_eq_single j,ite_eq_left rfl]
    · intro i _ n
      exact ite_eq_right fun a => n (Z8.delta_inj h (add_left_cancel a)).1.symm
    simp
  have g : oneWay F (x + Period.shift j) x = 0 := by
    apply sum_eq_zero
    intro i _
    refine ite_eq_right fun a => ?_
    have v : (Z8.delta j true : Sites d L) = Z8.delta i false := by
      rw [add_assoc] at a
      have b : (Period.shift j : Sites d L) = -Period.shift i :=
        eq_neg_of_add_eq_zero_left (by simpa using a.symm)
      simpa [Period.shift,Z8.delta,Pi.single_neg] using b
    exact Bool.false_ne_true (Z8.delta_inj h v).2.symm
  rw [link,f,g,sub_zero]

end Bend
end HH

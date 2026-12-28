module

public import Holstein.Dial

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Phase

variable {N : ℕ}


def rewind (x : Spin N) : Spin N := (x.1,!x.2.1,x.2.2.rev)
def centre (N : ℕ) := π + π*((N:ℝ)-1)/N

theorem twice : Function.Involutive (@rewind N) := by
  intro x
  simp [rewind]

theorem angle_rev (x : Spin N) :
    arg (rewind x).2 = -arg x.2 + centre N := by
  rcases x with ⟨c,k,j⟩
  have h : j.rev.val + j.val + 1 = N := by
    simp only [Fin.val_rev];omega
  have d : (j.rev.val:ℝ) + j.val + 1 = N := by exact_mod_cast h
  have a : (j.rev.val:ℝ) = N-1-j.val := by linarith
  cases k <;> simp only [arg,rewind,Bool.not_true,Bool.not_false,ite_true,
    Bool.false_eq_true,ite_false,a,centre] <;> ring

theorem both_rev (x y : Spin N) : gap (rewind x) (rewind y) = -gap x y := by
  rw [gap,angle_rev,angle_rev,gap];ring

end Tri
end HH

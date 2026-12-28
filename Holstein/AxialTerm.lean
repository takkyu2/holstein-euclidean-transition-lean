module

public import Holstein.AxialMask

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Word Matrix Heat Flow Macro Transport EndTrace Moment Color

def axialTerm (X : Type) [Fintype X] [DecidableEq X] (w R : ℝ) (a : Color) (k : ℤ) :=
  if k = 0 then readOp X (linearMask w a) else if a = sc then band X R k else 0

theorem axial_shift (X : Type) [Fintype X] [DecidableEq X] (w R : ℝ) (a : Color) (k : ℤ) :
    Shifts (axialTerm X w R a k) k := by
  rw [axialTerm]
  split
  · subst k
    exact diag_shift (fun i : Spins X => linearMask w a (pairZ i))
  split
  · exact band_shift X R k
  intro i j h
  exact (h rfl).elim

theorem axial_bound (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (w : ℝ) {R : ℝ} (r : 1/3 < R) (a : Color) (k : ℤ) :
    Bnd (axialTerm X w R a k) (6^k.natAbs) := by
  rw [axialTerm]
  split
  · subst k
    simpa using masked_bnd X (linear_ok w a)
  split
  · exact unit_power (rotate_bound X r _) _
  exact Bnd.zero.mono (by positivity)

theorem axial_fixed (m : ℕ) (w R : ℝ) (a : Color) (n : ℤ) :
    central (axialTerm (Fin m) w R a n) := by
  rw [axialTerm]
  split
  · exact T5.fixed_read m _
  split
  · exact T5.fixed_power (T5.fixed_rotate m R _) _
  exact fun _ _ _ => rfl

end Phase
end HH

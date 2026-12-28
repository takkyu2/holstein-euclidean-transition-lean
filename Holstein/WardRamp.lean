module

public import Holstein.WardRoad
public import Holstein.RingDistance

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Ward

open Word Matrix Product Heat Flow Macro Transport Gauge

open Period Z8
variable {d L : ℕ} [NeZero L] (h : 4 ≤ L)
    (F : Roads d L → ℝ) (x : Sites d L) (j : Roads d L) (u : ℝ)


def ramp (r : Fin L) : ℝ := if 2*r.val ≤ L then r.val else (r.val:ℝ)-L

include h in
theorem kink (r : Fin L) :
    ramp (r+1) - ramp r = 1 ∨
      (ramp (r+1) - ramp r = 1-(L:ℝ) ∧ L ≤ 4*wrap (r+1)) := by
  have v : (r+1).val = (r.val+1)%L := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < L by omega)]
  by_cases e : r.val+1 < L
  · rw [Nat.mod_eq_of_lt e] at v
    unfold ramp wrap
    rw [v,Nat.cast_add,Nat.cast_one]
    by_cases p : 2*(r.val+1) ≤ L
    · left;rw [ite_eq_left p,ite_eq_left (by omega)];ring
    rw [ite_eq_right p]
    by_cases t : 2*r.val ≤ L
    · rw [ite_eq_left t]
      exact .inr ⟨by ring,by omega⟩
    left;rw [ite_eq_right t];ring
  rw [show r.val+1=L by omega,Nat.mod_self] at v
  have f : (L:ℝ) = r.val+1 := by exact_mod_cast (show L=r.val+1 by omega)
  left;unfold ramp
  rw [v,ite_eq_left (by omega),ite_eq_right (by omega),Nat.cast_zero,f];ring

def potential (y : Sites d L) := ∑ a, F (x,a) * ramp (x a - y a)

theorem one_axis : diff (potential F x) j =
    F (x,j.2) * (ramp (x j.2-j.1 j.2) - ramp ((x j.2-j.1 j.2)-1)) := by
  rw [diff,streets,potential,potential,← sum_sub_distrib,sum_eq_single j.2]
  · simp [Period.shift,delta,sub_sub,mul_sub]
  · intro i _ e
    simp [Period.shift,delta,Pi.single_eq_of_ne e]
  simp

end Ward
end HH

module

public import Holstein.PortTerms

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Port

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Phase.Color

variable {ρ₀ : Option Bool} {c H x y r U k : ℝ} {s : Cell.Spin} {h : ℕ → ℝ}


theorem act_shift (o : Option Bool) (X : Type) [Fintype X] [DecidableEq X]
    (w R : ℝ) (a : Color) (k : ℤ) : Shifts (act o X w R a k) k := by
  cases o
  · exact axial_shift X w R a k
  simp only [act,singleTerm]
  split
  · subst k
    exact diag_shift (fun i : Spins X => partMask w a (pairZ i))
  intro i j h
  exact band_shift X R k i j (fun e => h (by simp only [Matrix.smul_apply,e,smul_zero]))

theorem act_fixed (o : Option Bool) (m : ℕ) (w R : ℝ) (a : Color) (n : ℤ) :
    central (act o (Fin m) w R a n) := by
  cases o
  · exact axial_fixed m w R a n
  simp only [act,singleTerm]
  split
  · exact T5.fixed_read m _
  have q : central (band (Fin m) R n) := T5.fixed_power (T5.fixed_rotate m R _) _
  exact fun p i j => congrArg ((1/4:ℝ) • ·) (q p i j)

theorem act_bound (o : Option Bool) (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (w : ℝ) {R : ℝ} (r : 1/3 < R) (a : Color) (k : ℤ) :
    Bnd (act o X w R a k) (6^k.natAbs) := by
  cases o
  · exact axial_bound X w r a k
  simp only [act,singleTerm]
  split
  · subst k
    simpa using masked_bnd X (part_ok w a)
  have q : Bnd (band X R k) (6 ^ k.natAbs) := unit_power (rotate_bound X r _) _
  exact (q.smul (1/4)).mono (mul_le_of_le_one_left (by positivity) (by norm_num))

theorem uncut_cap (o : Option Bool) (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (w R : ℝ) (a : Color) (k : ℤ) (K : ℕ) :
    Bnd (sectionOp (uncut o X w R a k) K) (|(quantum R)⁻¹| ^ k.natAbs) := by
  cases o
  · exact axial_cap ..
  simp only [uncut,singleBare]
  split
  · subst k
    rw [single_cut,Int.natAbs_zero,pow_zero]
    exact Bnd.diag zero_le_one fun _ => part_bound w a _
  exact ((band_cap X R k K).smul (1/4)).mono
    (mul_le_of_le_one_left (by positivity) (by norm_num))

end Port
end HH

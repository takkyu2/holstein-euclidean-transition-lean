module

public import Holstein.TransferEnergy

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Transition

open Word Matrix Heat Flow EndTrace Bridge Schur

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] {K : ℕ}
    {g : E → Link W} {T : Op (State W K)}


def signAt (e : Link W) (u : Bool) := if e.normal then sign u else 1

def active (e : Link W) (s : Low W) : Prop := s e.y = chip e.normal (s e.x)
instance decidableActive (e : Link W) (s : Low W) : Decidable (active e s) :=
  inferInstanceAs (Decidable (s e.y = chip e.normal (s e.x)))

def amplitude (e : Link W) (s : Low W) (p : Exc K) :=
  if active e s then e.scale * signAt e p.1 * shift (s e.x) 0 p.2.1 * shift (s e.y) 0 p.2.2 else 0

def Columns (g : E → Link W) (T : Op (State W K)) :=
  ∀ (s : Low W) (f : State W K → ℝ), ∑ z, T z (ground K s) * f z =
    ∑ i, ∑ p : Exc K, amplitude (g i) s p * f (hit (g i) s p)

theorem column (c : Columns g T) (s : Low W) (z : State W K) :
    T z (ground K s) = ∑ i, ∑ p : Exc K,
      if hit (g i) s p = z then amplitude (g i) s p else 0 := by
  simpa only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
    using c s (fun w => if w = z then 1 else 0)

theorem forbid (c : Columns g T) (s t : Low W) :
    T (ground K s) (ground K t) = 0 := by simp [column c,not_ground]

theorem return_entry (c : Columns g T) (f : Simple g) (s t : Low W) (i : E) (p : Exc K) :
    T (hit (g i) t p) (ground K s) =
      if outside (g i) s t then amplitude (g i) s p else 0 := by
  classical
  rw [column c,sum_eq_single_of_mem i (mem_univ _)]
  · rw [sum_eq_single_of_mem p (mem_univ _)]
    · simp [collide]
    intro q _ d
    exact ite_eq_right (fun a => d ((collide ..).mp a).1)
  intro j _ d
  exact sum_eq_zero fun q _ => ite_eq_right (fun a => d (same_edge f a))

end Transition
end HH

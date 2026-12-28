module

public import Holstein.TransferCore
public import Holstein.TransferEmbed

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Transition

open Word Matrix Heat Flow EndTrace Bridge Schur

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] {K : ℕ}
    {g : E → Link W} {T : Op (State W K)}


def stringOf (f : W → Bool) (z : State W K) : ℝ :=
  ∏ i, if f i then sign (z i).1.1 else 1

structure Route (e : Link W) where
  hand : Bool
  tail : W → Bool
  dropX : tail e.x = false
  dropY : tail e.y = false

def localHop (K : ℕ) (e : Link W) (r : Route e) : Op (State W K) :=
  e.scale • (place e (core K e.normal r.hand) * diagonal (stringOf r.tail))

omit [DecidableEq W] in
theorem string_sq (f : W → Bool) (z : State W K) : stringOf f z ^ 2 = 1 := by
  rw [stringOf,← prod_pow]
  exact prod_eq_one fun i _ => by split <;> simp

omit [DecidableEq W] in
theorem string_ground (f : W → Bool) (K : ℕ) (s : Low W) : stringOf f (ground K s) = 1 := by
  simp [stringOf,ground,vac,sign]

theorem string_free (e : Link W) (r : Route e) (z : State W K) (p : Duo K) :
    stringOf r.tail (changePair e z p) = stringOf r.tail z := by
  refine prod_congr rfl fun i _ => ?_
  by_cases a : i = e.x
  · simp [a,r.dropX]
  by_cases b : i = e.y
  · simp [b,r.dropY]
  rw [changePair,elsewhere _ _ _ _ a b]

theorem local_symm (K : ℕ) (e : Link W) (r : Route e) :
    (localHop K e r)ᵀ = localHop K e r := by
  rw [localHop,transpose_smul,transpose_mul,diagonal_transpose,place,
    (pair_law _ e).trans,core_T]
  congr 1
  ext i j
  rw [diagonal_mul,mul_diagonal,embed,of_apply]
  split
  · next h =>
    have a := string_free e r i (pair e j)
    rw [h] at a
    rw [a,mul_comm]
  simp

theorem local_bound (K : ℕ) (e : Link W) (r : Route e) :
    Bnd (localHop K e r) (|e.scale| * 16) := by
  have u : Bnd (diagonal (stringOf (K:=K) r.tail)) 1 := by
    refine Bnd.diag zero_le_one fun i => le_of_sq_le_sq ?_ zero_le_one
    rw [sq_abs,string_sq,one_pow]
  simpa only [localHop,place,mul_one] using
    ((((pair_law _ e).bound (core_bound K e.normal r.hand)).mul u).smul e.scale)

end Transition
end HH

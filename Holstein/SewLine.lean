module

public import Holstein.SewMode

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sew

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle Transition Relay

variable {W X V : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] {K m : ℕ}


def trail (K : ℕ) (f : W → Bool) := diagonal (stringOf (K:=K) f)

def mix (f g : W → Bool) (i : W) := xor (f i) (g i)

def skip (x : W) (g : W → Bool) (i : W) := if i=x then false else g i

theorem trail_mul (K : ℕ) (f g : W → Bool) :
    trail K f * trail K g = trail K (mix f g) := by
  rw [trail,trail,trail,diagonal_mul_diagonal]
  congr 1
  funext s
  rw [stringOf,stringOf,stringOf,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold mix
  cases f i <;> cases g i <;> simp

theorem trail_slot {x : W} (A : Op (Ion K)) {f : W → Bool} (e : f x = false) :
    trail K f * Bundle.slot x A = Bundle.slot x A * trail K f := by
  ext s t
  rw [trail,diagonal_mul,mul_diagonal,slot_place]
  split
  · next h =>
    rw [mul_comm]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    by_cases n : i=x
    · simp [n,e]
    rw [(patch s t x).mp h i n]
  simp

theorem trail_out (K : ℕ) (x : W) {f : W → Bool} (e : f x = true) :
    trail K f = Bundle.slot x (parity K) * trail K (skip x f) := by
  rw [Transition.parity,at_diag,trail,trail,diagonal_mul_diagonal]
  congr 1
  funext s
  unfold stringOf
  rw [← Fintype.prod_ite_eq x (fun _ => sign (s x).1.1) (M:=ℝ),← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases n : i=x
  · simp [n,e,skip]
  simp [n,skip,Ne.symm n]

theorem slot_T (x : W) (A : Op (Ion K)) :
    (Bundle.slot x A)ᵀ = Bundle.slot x Aᵀ := by
  rw [as_embed,as_embed,(place_law x).trans]

theorem line_T {x : W} (A : Op (Ion K)) {f : W → Bool} (e : f x = false) :
    (line K x A f)ᵀ = line K x Aᵀ f := by
  rw [line,line,transpose_mul,diagonal_transpose,slot_T]
  exact trail_slot _ e

theorem line_eq (x : W) (A : Op (Ion K)) (f : W → Bool) :
    line K x A f = Bundle.slot x A * trail K f := rfl

end Sew
end HH

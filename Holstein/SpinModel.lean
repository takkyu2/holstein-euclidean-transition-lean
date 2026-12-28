module

public import Holstein.Specification

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix

abbrev Spins (X : Type) := Conf X Bool

def recovery : Op (Bool × Bool) :=
  of fun u v => if u.2 = !u.1 ∧ v.2 = !v.1 then
    2 * (if u.1 = v.1 then Δ*J else J) else 0

def axial {X : Type} [Fintype X] (σ : Spins X) := ∑ i, -sign (σ i)

def spin {X : Type} [Fintype X] [DecidableEq X] (w : Edge X → ℝ) (h : ℝ) :
    Op (Spins X) :=
  - (∑ e, (w e)^2 • bond e recovery) - h • diagonal axial

def atomGround {X : Type} (K : ℕ) (σ : Spins X) : Basis X K :=
  fun i => vac (σ i)

end Flow
end HH

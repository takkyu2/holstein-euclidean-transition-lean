module

public import Holstein.LockCompose

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lock

open Word Matrix Phase Port Bundle Transition Relay Sew Join

variable {I J M Y : Type} [Zero M] {p : I → ℝ} {q : J → ℝ} {b : Bool}


structure Bits (I : Type) where
  first : I → ℝ
  total : I → ℝ
  one : Sign first
  two : Sign total

def Homog (a : Bits I) (b : Bool) (A : Matrix I I M) :=
  Grade a.first b A ∧ Grade a.total false A

def toggle (p q : ℝ) := if p = 1 then (1:ℝ) else q

def phase (l : Bool) (a : Bits I) (c : Bits J) (x : I × J) :=
  if l then toggle (a.first x.1) (c.total x.2)
  else toggle (c.first x.2) (a.total x.1)

variable (l : Bool) (a : Bits I) (c : Bits J)

theorem square : Sign (phase l a c) := by
  intro x
  cases l
  · change toggle (c.first x.2) (a.total x.1) * toggle (c.first x.2) (a.total x.1) = 1
    unfold toggle;split
    · exact one_mul _
    exact a.two _
  change toggle (a.first x.1) (c.total x.2) * toggle (a.first x.1) (c.total x.2) = 1
  unfold toggle;split
  · exact one_mul _
  exact c.two _

theorem frozen {N : Type} [Zero N] {A : Matrix I I M} {B : Matrix J J N}
    (d : Homog a false A) (e : Homog c false B)
    {i j : I × J} (x : A i.1 j.1 ≠ 0) (y : B i.2 j.2 ≠ 0) :
    phase l a c i = phase l a c j := by
  rw [phase,phase,d.1.keep x,d.2.keep x,e.1.keep y,e.2.keep y]

theorem ratio {x y : ℝ} (a : x = -y) (b : y = 1 ∨ y = -1) (z : ℝ) :
    toggle x z * toggle y z = z := by
  rcases b with rfl|rfl <;> norm_num [toggle,a]

end Lock
end HH

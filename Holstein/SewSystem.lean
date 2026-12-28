module

public import Holstein.SewHop

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sew

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle Transition Relay

variable {W X V : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] {K m : ℕ}
variable {E F : Type} [Fintype E] [Fintype F]


structure Trial (o : Option Bool) where
  D : Book o
  m : ℕ
  K : ℕ
  t : ℝ

abbrev Run := Trial none

structure Tag where
  color : Color
  tilt : ℂ
  angle : ℝ
  pick : Option (Site ℕ)

def Tag.selected (m : ℕ) (z : Tag) := Relay.decode m z.pick

def Trial.time (R : Trial ρ₀) := spinBeta (Fin R.m) R.D.c / R.t^2
def Trial.h (R : Trial ρ₀) := fieldAt R.D R.m

abbrev Space (R : Trial ρ₀) (V : Type) := State (Atom V R.m) R.K

def pad (R : Trial ρ₀) (z : V → Tag) : COp (Space R V) :=
  tested R.m R.K R.D (Tag.color ∘ z) (Tag.tilt ∘ z) (Tag.angle ∘ z) (Tag.selected R.m ∘ z) R.t

def home (R : Trial ρ₀) (o : Layout (Atom V R.m)) (v : V) :=
  ∑ e : Edge (Fin R.m), hopMode R.K o (v,left e) (v,right e)

def bridge (R : Trial ρ₀) (o : Layout (Atom V R.m)) (v w : V) :=
  ∑ b : Bool, ∑ j : Fin R.m, hopMode R.K o (v,b,j) (w,!b,j)

def flow (R : Trial ρ₀) (g : E → V × V) (o : Layout (Atom V R.m)) :=
  (∑ v, home R o v) + ∑ i, bridge R o (g i).1 (g i).2

def body (R : Trial ρ₀) (g : E → V × V) (o : Layout (Atom V R.m)) : Op (Space R V) :=
  diagonal Transition.cost - R.t • flow R g o - R.t^2 • diagonal (Transition.bias R.h)

def read (R : Trial ρ₀) (g : E → V × V) (z : V → Tag) :=
  trace (pad R z * NormedSpace.exp ((-R.time) • complexify (body R g (seq _))))

omit [DecidableEq V] in
theorem pad_even {R : Trial ρ₀} {z : V → Tag} {i j : Space R V}
    (e : pad R z i j ≠ 0) : flags i = flags j := by
  simp only [pad,tested,rel_at,pack_apply,sensor_apply,prod_mul_distrib] at e
  exact insert_even R.D (Tag.color ∘ z) (Tag.tilt ∘ z) (Tag.angle ∘ z)
    (s:=i) (t:=j) (by simpa only [insertAll,rel_at,pack_apply] using right_ne_zero_of_mul e)

theorem flip_body (R : Trial ρ₀) (g : E → V × V) (o p : Layout (Atom V R.m)) :
    twist (Sew.factor o p) (body R g o) = body R g p := by
  simp only [body,twist_sub,twist_diag (fac_sq o p),twist_scalar,flow,twist_add,
    home,bridge,twist_sum,flip_hop]

theorem reading (R : Trial ρ₀) (g : E → V × V) (z : V → Tag) (o : Layout (Atom V R.m)) :
    read R g z = trace (pad R z * NormedSpace.exp ((-R.time) • complexify (body R g o))) := by
  rw [read,← flip_body R g o (seq _)]
  exact heat_equiv (fac_sq o (seq _)) (fun s t e => by
    unfold Sew.factor
    rw [pad_even (R:=R) (z:=z) e]) _ _

end Sew
end HH

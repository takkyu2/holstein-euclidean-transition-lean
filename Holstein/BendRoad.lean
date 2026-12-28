module

public import Holstein.JoinGlued

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bend

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (g : E → V × V) (q : E → ℂ) (z : V → Sew.Tag)


def pulse (z : ℂ) (r : Bool) := Complex.exp (-Complex.I * (sign r:ℂ) * z / 2)

theorem pulse_neg (z : ℂ) (r : Bool) : pulse (-z) r = pulse z (!r) := by
  cases r <;> simp [pulse,sign]

def arrow (K : ℕ) (o : Layout X) (x y : X) (r γ : Bool) :=
  if r then (mode K o y γ)ᵀ * mode K o x γ else (mode K o x γ)ᵀ * mode K o y γ

def changeHop (K : ℕ) (o : Layout X) (x y : X) (u : ℂ) :=
  ∑ r : Bool, ∑ γ : Bool, (pulse u r-1) • complexify (arrow K o x y r γ)

def channel (o : Layout (Atom V S.m)) (v w : V) (u : ℂ) :=
  ∑ b : Bool, ∑ j : Fin S.m, changeHop S.K o (v,b,j) (w,!b,j) u

def sumHop (o : Layout (Atom V S.m)) :=
  ∑ i, channel S o (g i).1 (g i).2 (q i)

def matrix (o : Layout (Atom V S.m)) :=
  (-S.time) • complexify (body S g o) + (S.time*S.t) • sumHop S g q o

def entry :=
  trace (Sew.pad S z * NormedSpace.exp (matrix S g q (seq _)))

theorem idle : entry S g 0 z = Sew.read S g z := by
  simp [entry,matrix,sumHop,channel,changeHop,pulse,Sew.read]

theorem reverse (o : Layout X) (x y : X) (u : ℂ) :
    changeHop K o y x (-u) = changeHop K o x y u := by
  -- Reindex on the direction bit before expanding the electron matrices.
  have h (r γ : Bool) : arrow K o y x r γ = arrow K o x y (!r) γ := by
    cases r <;> simp only [arrow,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false]
  let f (r : Bool) := ∑ γ : Bool, (pulse u r-1) • complexify (arrow K o x y r γ)
  have reindex : (∑ r : Bool, f (!r)) = ∑ r : Bool, f r := by
    simp only [Fintype.sum_bool,Bool.not_true,Bool.not_false]
    exact add_comm _ _
  refine Eq.trans ?_ reindex
  unfold changeHop
  refine sum_congr rfl fun r _ => sum_congr rfl fun γ _ => ?_
  rw [pulse_neg,h]

theorem swap (o : Layout (Atom V S.m)) (v w : V) (u : ℂ) :
    channel S o w v (-u) = channel S o v w u := by
  simp only [channel,Fintype.sum_bool,reverse]
  rw [add_comm];rfl

end Bend
end HH

module

public import Holstein.JoinSplit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Join

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}


def chain {Y Z : Type} (a : Layout Y) (b : Layout Z) : Layout (Y ⊕ Z) where
  front
    | .inl x, .inl y => a.front x y
    | .inr x, .inr y => b.front x y
    | .inl _, .inr _ => false
    | .inr _, .inl _ => true
  self i := by cases i <;> simp [a.self,b.self]
  opp i j h := by
    rcases i with i|i <;> rcases j with j|j
    · exact a.opp _ _ (fun e => h (congrArg Sum.inl e))
    · simp [sign]
    · simp [sign]
    exact b.opp _ _ (fun e => h (congrArg Sum.inr e))

def both (a : Layout (V × X)) (b : Layout (W × X)) : Layout ((V ⊕ W) × X) :=
  (chain a b).pull (apartSites V W X).symm.toEmbedding

def outer {Y : Type} (a : Layout Y) (h : Bool) (x y : Y) :=
  if h then a.front y x else a.front x y

def arm {Y : Type} [Fintype Y] [DecidableEq Y] (K : ℕ)
    (a : Layout Y) (h : Bool) (x : Y) (r γ : Bool) :=
  Sew.line K x (legAt K h r γ) (outer a h x)

def allSign (i : State V K) := stringOf (fun _ => true) i
def P (V : Type) [Fintype V] [DecidableEq V] (K : ℕ) :=
  diagonal (allSign (V:=V) (K:=K))

omit [DecidableEq V] in
theorem all_sq (i : State V K) :
    allSign i * allSign i = 1 := by
  rw [← sq,allSign,string_sq]

theorem PP (V : Type) [Fintype V] [DecidableEq V] (K : ℕ) : P V K * P V K = 1 := by
  rw [P,diagonal_mul_diagonal]
  simp only [all_sq,diagonal_one]

end Join
end HH

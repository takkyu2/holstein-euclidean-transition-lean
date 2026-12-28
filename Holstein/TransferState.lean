module

public import Holstein.RelayThermal

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Transition

open Word Matrix Heat Flow EndTrace Bridge Schur

variable {W E : Type} [DecidableEq W] {K : ℕ}


/-- The ends are sites, with both group and orbital index specified. -/
structure Link (W : Type) where
  x : W
  y : W
  sep : x ≠ y
  normal : Bool
  scale : ℝ

abbrev State (W : Type) (K : ℕ) := W → Ion K
abbrev Low (W : Type) := W → Bool
abbrev Exc (K : ℕ) := Bool × Ph K × Ph K

def ground (K : ℕ) (s : Low W) : State W K := fun i => vac (s i)
def first (K : ℕ) (p : Exc K) : Ion K := ((true,p.1),p.2.1)
def second (K : ℕ) (e : Link W) (p : Exc K) : Ion K := ((true,chip e.normal p.1),p.2.2)

def both {I : Type} (e : Link W) (s : W → I) (a b : I) :=
  Function.update (Function.update s e.x a) e.y b

def hit (e : Link W) (s : Low W) (p : Exc K) : State W K :=
  both e (ground K s) (first K p) (second K e p)

def outside (e : Link W) (s t : Low W) : Prop := both e s (t e.x) (t e.y) = t

instance decidableOutside [Fintype W] (e : Link W) (s t : Low W) : Decidable (outside e s t) :=
  inferInstanceAs (Decidable (both e s (t e.x) (t e.y) = t))

theorem both_x {I : Type} (e : Link W) (s : W → I) (a b : I) : both e s a b e.x = a := by
  rw [both,Function.update_of_ne e.sep,Function.update_self]

theorem both_y {I : Type} (e : Link W) (s : W → I) (a b : I) : both e s a b e.y = b :=
  Function.update_self ..

theorem elsewhere {I : Type} (e : Link W) (s : W → I) (a b : I) {i : W}
    (h : i ≠ e.x) (d : i ≠ e.y) : both e s a b i = s i := by
  rw [both,Function.update_of_ne d,Function.update_of_ne h]

theorem off (e : Link W) (s t : Low W) :
    outside e s t ↔ ∀ i, i ≠ e.x → i ≠ e.y → s i = t i := by
  constructor
  · intro h i a b
    exact (elsewhere e _ _ _ a b).symm.trans (congrFun h i)
  intro h
  funext i
  by_cases a : i=e.x
  · subst i;exact both_x ..
  by_cases b : i=e.y
  · subst i;exact both_y ..
  exact (elsewhere e _ _ _ a b).trans (h i a b)

omit [DecidableEq W] in
theorem ground_inj (K : ℕ) : Function.Injective (ground (W:=W) K) := by
  intro s t e;funext i
  exact congrArg (fun z : Ion K => z.1.2) (congrFun e i)

end Transition
end HH

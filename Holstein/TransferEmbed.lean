module

public import Holstein.TransferState

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Transition

open Word Matrix Heat Flow EndTrace Bridge Schur

variable {W E : Type} [DecidableEq W] {K : ℕ}


def pair {I : Type} (e : Link W) (s : W → I) := (s e.x,s e.y)
def changePair {I : Type} (e : Link W) (s : W → I) (p : I × I) := both e s p.1 p.2

theorem pair_law (I : Type) (e : Link W) :
    Coord (pair (I:=I) e) (changePair e) := by
  refine ⟨fun i => ?_,fun i a => ?_,fun i a b => ?_⟩
  · simp [changePair,both,pair,Function.update_eq_self]
  · simp [pair,changePair,both_x,both_y]
  funext j
  by_cases a : j = e.x
  · simp [a,changePair,both_x]
  by_cases b : j=e.y
  · simp [b,changePair,both_y]
  simp [changePair,elsewhere _ _ _ _ a b]

def place {I : Type} [DecidableEq I] [Fintype W] (e : Link W) (M : Op (I × I)) :=
  embed (pair e) (changePair e) M

variable [Fintype W]

theorem place_entry {I : Type} [DecidableEq I] (e : Link W) (M : Op (I × I)) (s t : W → I) :
    place e M s t = if changePair e t (pair e s) = s then M (pair e s) (pair e t) else 0 := by
  rw [place,embed,of_apply]
  exact if_congr (pair_law I e).refl rfl rfl

theorem place_column {I : Type} [Fintype I] [DecidableEq I] (e : Link W) (M : Op (I × I))
    (t : W → I) (f : (W → I) → ℝ) :
    ∑ s, place e M s t * f s = ∑ p, M p (pair e t) * f (changePair e t p) := by
  symm
  refine Fintype.sum_of_injective (changePair e t) ((pair_law I e).inj t) _ _ ?_ ?_
  · intro s a
    rw [place_entry,ite_eq_right (fun h => a ⟨_,h⟩),zero_mul]
  intro q
  simp only [place_entry,(pair_law I e).get_put,↓reduceIte]

end Transition
end HH

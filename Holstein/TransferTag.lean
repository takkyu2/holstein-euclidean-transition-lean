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


def Simple (g : E → Link W) := ∀ i j,
  ((g i).x = (g j).x ∨ (g i).x = (g j).y) →
  ((g i).y = (g j).x ∨ (g i).y = (g j).y) → i = j

theorem odd_hit (e : Link W) (s : Low W) (p : Exc K) (i : W) :
    (hit e s p i).1.1 = true ↔ i = e.x ∨ i = e.y := by
  by_cases h : i = e.x
  · simp [h,hit,both_x,first]
  by_cases k : i = e.y
  · simp [k,hit,both_y,second]
  simp [hit,elsewhere _ _ _ _ h k,h,k,ground,vac]

theorem not_ground (e : Link W) (s t : Low W) (p : Exc K) : hit e s p ≠ ground K t := by
  intro h
  have r := (odd_hit e s p e.x).mpr (Or.inl rfl)
  rw [h] at r
  contradiction

theorem collide (e : Link W) (s t : Low W) (p q : Exc K) :
    hit e s p = hit e t q ↔ p = q ∧ outside e s t := by
  rw [off]
  constructor
  · intro h
    have a := congrFun h e.x
    have b := congrFun h e.y
    simp only [hit,both_x,both_y,first,second,Prod.mk.injEq,true_and] at a b
    refine ⟨Prod.ext a.1 (Prod.ext a.2 b.2),fun i u v => ?_⟩
    have r := congrFun h i
    rw [hit,hit,elsewhere _ _ _ _ u v,elsewhere _ _ _ _ u v] at r
    exact congrArg (fun z : Ion K => z.1.2) r
  rintro ⟨rfl,h⟩
  funext i
  by_cases a : i=e.x
  · rw [a,hit,hit,both_x,both_x]
  by_cases b : i=e.y
  · rw [b,hit,hit,both_y,both_y]
  rw [hit,hit,elsewhere _ _ _ _ a b,elsewhere _ _ _ _ a b,ground,ground,h i a b]

theorem same_edge {g : E → Link W} (f : Simple g) {i j : E} {s t : Low W} {p q : Exc K}
    (b : hit (g i) s p = hit (g j) t q) : i = j := by
  apply f
  · rw [← odd_hit (g j) t q,← b,odd_hit];exact Or.inl rfl
  · rw [← odd_hit (g j) t q,← b,odd_hit];exact Or.inr rfl

end Transition
end HH

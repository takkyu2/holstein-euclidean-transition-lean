module

public import Holstein.SprigPhase
public import Holstein.SprigOrgan
public import Holstein.SprigLinear

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Sprig

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join Period Bend
variable {ρ₀ : Option Bool}
variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (g : E → V × V) (q : E → ℂ) (z : V → Sew.Tag)

def lift (p : V → ℝ) : Atom V S.m → ℝ := fun x => p x.1

theorem stays (o : Layout (Atom V S.m)) (p : V → ℝ) (v : V) :
    Carries (lift S p) (complexify (home S o v)) (complexify (home S o v)) := by
  rw [home,sum_cast]
  apply carries_sum
  intro i
  rw [← off]
  exact fun x y => pass _ _ _ _ x y (by simp [lift])

def cross (o : Layout (Atom V S.m)) (v w : V) (t : ℂ) :=
  complexify (Sew.bridge S o v w) + Bend.channel S o v w t

theorem cross_pass (o : Layout (Atom V S.m)) (p : V → ℝ) (v w : V)
    {t u : ℂ} (h : u = t + ↑(p v - p w)) :
    Carries (lift S p) (cross S o v w u) (cross S o v w t) := by
  simp only [cross,Sew.bridge,Bend.channel,sum_cast,← sum_add_distrib,shifted]
  exact carries_sum fun _ => carries_sum fun _ => fun i j => pass o _ _ _ i j h

theorem motion (o : Layout (Atom V S.m)) (p : V → ℝ) (r : E → ℂ)
    (h : ∀ i, r i = q i + ↑(p (g i).1 - p (g i).2)) :
    Carries (lift S p) (Bend.matrix S g r o) (Bend.matrix S g q o) := by
  rw [isolate,isolate]
  refine Carries.plus (Carries.scale ((carries_diag _ _).minus ((carries_diag _ _).scale _)) _)
    (Carries.scale ?_ _)
  simp only [Sew.flow,sumHop,plus_cast,sum_cast,add_assoc,← sum_add_distrib]
  exact Carries.plus (carries_sum (stays S o p))
    (carries_sum fun i => cross_pass S o p _ _ (h i))

end Sprig
end HH

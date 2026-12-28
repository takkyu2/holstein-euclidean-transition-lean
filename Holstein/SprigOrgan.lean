module

public import Holstein.BendRoad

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

theorem sum_cast {I : Type} (A : E → Op I) :
    complexify (∑ i, A i) = ∑ i, complexify (A i) := by
  ext i j
  simp only [complexify,map_apply,Matrix.sum_apply,Complex.ofReal_sum]

theorem plus_cast {I : Type} (A B : Op I) :
    complexify (A+B) = complexify A + complexify B := by
  ext i j
  simp only [complexify,map_apply,Matrix.add_apply,Complex.ofReal_add]

theorem isolate (o : Layout (Atom V S.m)) :
    Bend.matrix S g q o =
      ((-S.time) • (complexify (diagonal Transition.cost) -
        S.t^2 • complexify (diagonal (Transition.bias S.h)))) +
        (S.time*S.t) • (complexify (Sew.flow S g o) + sumHop S g q o) := by
  ext i j
  simp only [Bend.matrix,body,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    complexify,map_apply,Complex.ofReal_sub,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.real_smul,Complex.ofReal_neg]
  ring

end Sprig
end HH

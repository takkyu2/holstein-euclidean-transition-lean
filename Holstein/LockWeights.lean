module

public import Holstein.LockAtom
public import Holstein.LockFactor

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lock

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Transition Relay Sew Join

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (a : Layout (Atom V S.m)) (b : Layout (Atom W S.m))
variable (g : E → V × V) (k : F → W × W) (p : G → V) (q : G → W)


theorem body_grade :
    Grade allSign false (body S g a) := by
  have d : Grade allSign false (Sew.flow S g a) := by
    unfold Sew.flow home Sew.bridge
    apply Grade.add
    · exact grade_sum _ fun _ _ => grade_sum _ fun _ _ => hop_grade _ _ _
    exact grade_sum _ fun _ _ => grade_sum _ fun _ _ => grade_sum _ fun _ _ => hop_grade _ _ _
  exact ((diag_grade _ _).sub (d.scale _)).sub ((diag_grade _ _).scale _)

omit [DecidableEq V] in
theorem pad_grade (z : V → Sew.Tag) :
    Grade allSign false (Sew.pad S z) := by
  intro i j u
  have d := Sew.pad_even (R:=S) (z:=z) u
  rw [show sign false = 1 by rfl,one_mul]
  refine prod_congr rfl fun x _ => ?_
  rw [show (i x).1.1 = (j x).1.1 from congrFun d x]

def bits (S : Trial ρ₀) (V W : Type) [Fintype V] [Fintype W] :
    Bits (Space S V × Space S W) where
  first i := allSign i.1
  total := diagPair allSign allSign
  one _ := all_sq _
  two := diag_sq all_sq all_sq

theorem idle :
    Homog (bits S V W) false (apart (body S g a) (body S k b)) := by
  have u : Grade allSign false (1:Op (Space S V)) := id_grade _
  have v : Grade allSign false (1:Op (Space S W)) := id_grade _
  exact ⟨((body_grade S a g).first _).add (u.first _),
    ((body_grade S a g).tensor v).add (u.tensor (body_grade S b k))⟩

omit [DecidableEq V] [DecidableEq W] in
theorem mask (z : V → Sew.Tag) (w : W → Sew.Tag) :
    Homog (bits S V W) false (box (Sew.pad S z) (Sew.pad S w)) := by
  have x := pad_grade S z
  have y := pad_grade S w
  refine ⟨x.one fun i j h => left_ne_zero_of_mul h,?_⟩
  intro i j u
  rw [box_at] at u
  change diagPair allSign allSign i = sign false * diagPair allSign allSign j
  rw [diagPair,diagPair,x.keep (left_ne_zero_of_mul u),y.keep (right_ne_zero_of_mul u)]
  exact (one_mul _).symm

end Lock
end HH

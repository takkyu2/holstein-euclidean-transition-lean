module

public import Holstein.LockWeights
public import Holstein.LockShuffle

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
variable {Y : Type} [Fintype Y] [DecidableEq Y]
    {U T B : Type} [Fintype U] [Fintype T] [Fintype B]
    (c : Layout (Atom X S.m)) (d : Layout (Atom Y S.m))
    (u : U → X × X) (v : T → Y × Y) (x : B → X) (y : B → Y)
    (l : Bool)


def wires (S : Trial ρ₀) (l : Bool) (a : Layout (Atom V S.m)) (b : Layout (Atom W S.m))
    (p : G → V) (q : G → W) :=
  ∑ i : G, acrossCells S l l a b (p i) (q i)

theorem wires_grade (l : Bool) : Homog (bits S V W) true (wires S l a b p q) := by
  rw [wires,← matching]
  have h (i : Leads G S.m) : Grade allSign true (endOf S a l p i) := arm_grade _ _ _ _ _
  have j (i : Leads G S.m) : Grade allSign true (endOf S b l q i) := arm_grade _ _ _ _ _
  constructor
  · exact grade_sum _ fun i _ => (h i).first _
  exact grade_sum _ fun i _ => (h i).tensor (j i)

def jointState (S : Trial ρ₀) (V W X Y : Type) :
    (Space S V × Space S W) × (Space S X × Space S Y) ≃
      Space S (V ⊕ X) × Space S (W ⊕ Y) :=
  (swap _ _ _ _).trans (Equiv.prodCongr (stack S V X) (stack S W Y))

omit [Fintype V] [Fintype W] [Fintype X] [Fintype Y] [DecidableEq V] [DecidableEq W] [DecidableEq X] [DecidableEq Y] in
theorem interleave (A : Op (Space S (V ⊕ X))) (B : Op (Space S (W ⊕ Y))) :
    rel (jointState S V W X Y) (tensor A B) =
      rel (swap _ _ _ _) (tensor (rel (stack S V X) A) (rel (stack S W Y) B)) := rfl

theorem powers :
    rel (jointState S V W X Y)
      (apart (body S (blocks g u) (both a c)) (body S (blocks k v) (both b d))) =
    apart (apart (body S g a) (body S k b)) (apart (body S u c) (body S v d)) := by
  change rel (swap _ _ _ _) (rel (Equiv.prodCongr (stack S V X) (stack S W Y))
    (apart (body S (blocks g u) (both a c)) (body S (blocks k v) (both b d)))) = _
  rw [rel_apart,disconnected,disconnected,rearrange_apart]

end Lock
end HH

module

public import Holstein.LockArms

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
variable (z : V → Sew.Tag) (w : W → Sew.Tag) (z' : X → Sew.Tag) (w' : Y → Sew.Tag)


def halves (p : G → V) (x : B → X) : G ⊕ B → V ⊕ X := Sum.map p x

theorem combined :
    rel (jointState S V W X Y)
      (Join.core S l l (both a c) (both b d)
        (blocks g u) (blocks k v) (halves p x) (halves q y)) =
      entangled l (bits S V W) (bits S X Y)
        (apart (body S g a) (body S k b)) (wires S l a b p q)
        (apart (body S u c) (body S v d)) (wires S l c d x y) S.t := by
  rw [Join.core,rel_minus,powers,rel_scale,rel_sum,Fintype.sum_sum_type,entangled]
  simp only [halves,Sum.map_inl,Sum.map_inr,across_left,across_right,wires,sum_left,sum_right]

omit [DecidableEq V] [DecidableEq W] [DecidableEq X] [DecidableEq Y] in
theorem marked :
    rel (jointState S V W X Y)
      (box (Sew.pad S (Sum.elim z z')) (Sew.pad S (Sum.elim w w'))) =
      box (box (Sew.pad S z) (Sew.pad S w)) (box (Sew.pad S z') (Sew.pad S w')) := by
  change rel (swap _ _ _ _) (rel (Equiv.prodCongr (stack S V X) (stack S W Y))
    (box (Sew.pad S (Sum.elim z z')) (Sew.pad S (Sum.elim w w')))) = _
  rw [rel_box,Join.insert,Join.insert,rearrange_box]

end Lock
end HH

module

public import Holstein.LockTie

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


set_option synthInstance.maxSize 512 in
theorem product :
    duet S l l (blocks g u) (blocks k v) (halves p x) (halves q y) (Sum.elim z z') (Sum.elim w w') =
      duet S l l g k p q z w * duet S l l u v x y z' w' := by
  let a : Layout (Atom V S.m) := seq _
  let b : Layout (Atom W S.m) := seq _
  let c : Layout (Atom X S.m) := seq _
  let d : Layout (Atom Y S.m) := seq _
  rw [duet,Join.rearrange S _ _ _ _ _ _ _ _ _ _ (both a c) (both b d),
    stitched,stat_rel (jointState S V W X Y),marked,combined]
  exact remove l (bits S V W) (bits S X Y)
    (idle S a b g k) (idle S c d u v)
    (wires_grade S a b p q l) (wires_grade S c d x y l)
    (mask S z w) (mask S z' w') S.time S.t

end Lock
end HH

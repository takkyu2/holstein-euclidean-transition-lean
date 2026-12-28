module

public import Holstein.BendPulse

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bend

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (a : Layout (Atom V S.m)) (b : Layout (Atom W S.m))
variable (g : E → V × V) (k : F → W × W)
variable (p : G → V) (r : G → W) (u : G → ℂ) (z : V → Sew.Tag) (w : W → Sew.Tag)


theorem through_matrix (t : 0 < S.t) :
    Fold.join (Fold.padLeft (signal S u) (face S true a g p z))
      (Fold.padRight (face S false b k r w)) =
    rel (stack S V W) (matrix S (attached g k p r) (extra u) (both a b)) := by
  rw [offset,Join.sync_join _ _ _ _ _ _ _ _ _ _ _ t,
    matrix,rename_add,rel_scale,rename_real,Join.through,rel_scale,Bend.through,Finset.smul_sum]
  refine congrArg₂ (fun x y : COp (Space S V × Space S W) => x+y) rfl ?_
  refine sum_congr rfl fun i _ => ?_
  dsimp only [Join.face]
  rw [Fold.twin_real,Real.mul_self_sqrt (amplitude S t),sync,smul_comm]
  rfl

theorem cut (t : 0 < S.t) :
    Fold.pairTrace (Fold.padLeft (signal S u) (face S true a g p z))
      (Fold.padRight (face S false b k r w)) =
      entry S (attached g k p r) (extra u) (Sum.elim z w) := by
  rw [Fold.pairTrace,through_matrix _ _ _ _ _ _ _ _ _ _ t,any_layout _ _ _ _ (both a b),
    rel_heat (stack S V W),Join.insert]
  have h := sync_probes S a b g k p r true false z w
  dsimp only [Fold.padLeft,Fold.padRight]
  rw [h]
  rfl

end Bend
end HH

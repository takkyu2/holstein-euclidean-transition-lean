module

public import Holstein.ReplicaArc

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Replica

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bridge Bundle Transition Relay Sew Join

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (p : G → V) (q : G → W)
variable {a : Layout V} {b : Layout W} {g : E → Arc V} {k : F → Arc W}
    (h : straight g a) (r : straight k b)
variable (S : Trial ρ₀) (l : Bool) (z : V → Sew.Tag) (w : W → Sew.Tag)


theorem raw_matrix :
    rel (stack S V W) (Transition.ham S.K
      (Relay.wire S.m (curves (banked g k) (copies p q))) (path S.m (ordered h r) l (copies p q))
        S.h S.t) =
      Join.core S l l (order a S.m) (order b S.m) (Sew.ends g) (Sew.ends k) p q := by
  rw [Transition.ham,plus,both_ends]
  let U := blocks (Sew.ends g) (Sew.ends k)
  let o := Join.both (order a S.m) (order b S.m)
  change rel _ (diagonal Transition.cost - S.t •
    (Sew.flow S U o + added S a b l (copies p q)) - S.t^2 • diagonal (Transition.bias S.h)) = _
  have f : diagonal Transition.cost - S.t •
      (Sew.flow S U o + added S a b l (copies p q)) - S.t^2 • diagonal (Transition.bias S.h) =
      body S U o - S.t • added S a b l (copies p q) := by
    rw [body,smul_add];abel
  rw [f,rel_minus,rel_scale,added_group,disconnected];rfl

theorem raw_duet :
    duet S l l (Sew.ends g) (Sew.ends k) p q z w =
      rawTrace S.m S.K S.D (curves (banked g k) (copies p q))
        (path S.m (ordered h r) l (copies p q)) (Sew.Tag.color ∘ Sum.elim z w)
        (Sew.Tag.tilt ∘ Sum.elim z w) (Sew.Tag.angle ∘ Sum.elim z w) S.t
        (Sew.Tag.selected S.m ∘ Sum.elim z w) := by
  symm
  change stat S.time (Sew.pad S (Sum.elim z w)) (Transition.ham S.K
    (Relay.wire S.m (curves (banked g k) (copies p q))) (path S.m (ordered h r) l (copies p q))
      S.h S.t) = _
  rw [stat_rel (stack S V W),Join.insert,raw_matrix p q h r]
  exact Join.rearrange _ _ _ _ _ _ _ _ _ _ _ _ _

end Replica
end HH

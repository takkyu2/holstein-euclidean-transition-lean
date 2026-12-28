module

public import Holstein.JoinRead

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Join

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (a : Layout (Atom V S.m)) (b : Layout (Atom W S.m))
variable (g : E → V × V) (k : F → W × W) (p : G → V) (q : G → W)


def attached (g : E → V × V) (k : F → W × W) (p : G → V) (q : G → W) :
    (E ⊕ F) ⊕ G → (V ⊕ W) × (V ⊕ W) :=
  Sum.elim (blocks g k) (fun i => (.inl (p i),.inr (q i)))

def core (S : Trial ρ₀) (l h : Bool) (a : Layout (Atom V S.m)) (b : Layout (Atom W S.m))
    (g : E → V × V) (k : F → W × W) (p : G → V) (q : G → W) :=
  apart (body S g a) (body S k b) - S.t • ∑ i, acrossCells S l h a b (p i) (q i)

def stitched (S : Trial ρ₀) (l h : Bool) (a : Layout (Atom V S.m)) (b : Layout (Atom W S.m))
    (g : E → V × V) (k : F → W × W) (p : G → V) (q : G → W)
    (z : V → Sew.Tag) (w : W → Sew.Tag) :=
  stat S.time (box (Sew.pad S z) (Sew.pad S w)) (core S l h a b g k p q)

theorem flow_more :
    Sew.flow S (attached g k p q) (both a b) =
      Sew.flow S (blocks g k) (both a b) +
        ∑ i, Sew.bridge S (both a b) (.inl (p i)) (.inr (q i)) := by
  rw [Sew.flow,Sew.flow,Fintype.sum_sum_type (α₁:=E ⊕ F) (α₂:=G),add_assoc]
  rfl

theorem through :
    rel (stack S V W) (body S (attached g k p q) (both a b)) =
      core S true false a b g k p q := by
  have d : body S (attached g k p q) (both a b) =
      body S (blocks g k) (both a b) -
        S.t • ∑ i, Sew.bridge S (both a b) (.inl (p i)) (.inr (q i)) := by
    rw [body,flow_more,smul_add,body];abel
  rw [d,rel_minus,disconnected,rel_scale,rel_sum,core]
  simp_rw [between]

theorem link (z : V → Sew.Tag) (w : W → Sew.Tag) :
    Sew.read S (attached g k p q) (Sum.elim z w) =
      stitched S true false a b g k p q z w := by
  rw [Sew.reading _ _ _ (both a b)]
  change stat S.time _ (body S (attached g k p q) (both a b)) = _
  rw [stat_rel (stack S V W),insert,through];rfl

end Join
end HH

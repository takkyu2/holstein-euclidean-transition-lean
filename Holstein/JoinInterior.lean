module

public import Holstein.JoinPorts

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


theorem homes :
    rel (stack S V W) (∑ v, home S (both a b) v) =
      apart (∑ v, home S a v) (∑ v, home S b v) := by
  rw [Fintype.sum_sum_type,rel_plus,apart]
  simp only [home,rel_sum,sum_left,sum_right]
  exact congrArg₂ (·+·)
    (sum_congr rfl fun v _ => sum_congr rfl fun e _ => hop_L a b (v,left e) (v,right e))
    (sum_congr rfl fun w _ => sum_congr rfl fun e _ => hop_R a b (w,left e) (w,right e))

def first (W : Type) (g : E → V × V) (i : E) : (V ⊕ W) × (V ⊕ W) :=
  (.inl (g i).1,.inl (g i).2)
def last (V : Type) (k : F → W × W) (i : F) : (V ⊕ W) × (V ⊕ W) :=
  (.inr (k i).1,.inr (k i).2)

def blocks (g : E → V × V) (k : F → W × W) := Sum.elim (first W g) (last V k)

theorem starts (g : E → V × V) :
    rel (stack S V W) (∑ i, Sew.bridge S (both a b) (first W g i).1 (first W g i).2) =
      tensor (∑ i, Sew.bridge S a (g i).1 (g i).2) 1 := by
  simp only [Sew.bridge,rel_sum,sum_left]
  exact sum_congr rfl fun i _ => sum_congr rfl fun r _ => sum_congr rfl fun j _ =>
    hop_L a b ((g i).1,r,j) ((g i).2,!r,j)

theorem ends (k : F → W × W) :
    rel (stack S V W) (∑ i, Sew.bridge S (both a b) (last V k i).1 (last V k i).2) =
      tensor 1 (∑ i, Sew.bridge S b (k i).1 (k i).2) := by
  simp only [Sew.bridge,rel_sum,sum_right]
  exact sum_congr rfl fun i _ => sum_congr rfl fun r _ => sum_congr rfl fun j _ =>
    hop_R a b ((k i).1,r,j) ((k i).2,!r,j)

end Join
end HH

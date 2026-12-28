module

public import Holstein.JoinApart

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


variable (g : E → V × V) (k : F → W × W)

omit [DecidableEq V] [DecidableEq W] in
theorem insert (z : V → Sew.Tag) (w : W → Sew.Tag) :
    rel (stack S V W) (Sew.pad S (Sum.elim z w)) = box (Sew.pad S z) (Sew.pad S w) := by
  ext i j
  simp only [rel_at,Marks.each,Fintype.prod_sum_type,box_at]
  rfl

theorem multiply (z : V → Sew.Tag) (w : W → Sew.Tag) :
    Sew.read S (blocks g k) (Sum.elim z w) = Sew.read S g z * Sew.read S k w := by
  let a : Layout (Atom V S.m) := seq _
  let b : Layout (Atom W S.m) := seq _
  rw [Sew.reading _ _ _ (both a b)]
  change stat S.time (Sew.pad S (Sum.elim z w)) (body S (blocks g k) (both a b)) = _
  rw [stat_rel (stack S V W),disconnected,insert,stat_pair]
  rfl

theorem factor (z : V ⊕ W → Tri.Spin m) (u : ℂ) :
    Marks.graph S (blocks g k) z u =
      Marks.graph S g (z ∘ Sum.inl) u * Marks.graph S k (z ∘ Sum.inr) u := by
  have f (w : V ⊕ W → Sew.Tag) : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
    funext i;cases i <;> rfl
  rw [Marks.graph,f (Period.styleU S.D u ∘ z),multiply]
  rfl

end Join
end HH

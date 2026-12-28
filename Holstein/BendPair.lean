module

public import Holstein.BendSplit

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


variable (u : E → ℂ) (v : F → ℂ)

theorem blocks_matrix :
    rel (stack S V W) (matrix S (blocks g k) (Sum.elim u v) (both a b)) =
      box (matrix S g u a) 1 + box 1 (matrix S k v b) := by
  rw [matrix,rename_add,rel_scale,rename_real,disconnected,rel_scale,inner,
    apart,cplus,box_embed,box_embed,cIdentity,cIdentity,smul_add,smul_add,matrix,matrix]
  have l {I J : Type} (A B : COp I) (C : COp J) :
      box (A+B) C = box A C + box B C := by ext;simp [box_at,add_mul]
  have r {I J : Type} (A : COp I) (B C : COp J) :
      box A (B+C) = box A B + box A C := by ext;simp [box_at,mul_add]
  rw [l,r,box_left,box_left,box_right,box_right]
  abel

theorem multiply (z : V → Sew.Tag) (w : W → Sew.Tag) :
    entry S (blocks g k) (Sum.elim u v) (Sum.elim z w) =
      entry S g u z * entry S k v w := by
  rw [any_layout _ _ _ _ (both (seq _) (seq _)),rel_heat (stack S V W),
    Join.insert,blocks_matrix,box_exp,box_mul,box_trace];rfl

end Bend
end HH

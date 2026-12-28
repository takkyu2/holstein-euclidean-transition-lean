module

public import Holstein.JoinInterior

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

theorem inner_flow :
    rel (stack S V W) (Sew.flow S (blocks g k) (both a b)) =
      apart (Sew.flow S g a) (Sew.flow S k b) := by
  rw [Sew.flow,rel_plus,homes,Fintype.sum_sum_type,rel_plus]
  simp only [blocks,Sum.elim_inl,Sum.elim_inr,starts,Sew.flow,ends,apart,add_left,add_right]
  abel

theorem diagonal_pair {I J : Type} [DecidableEq I] [DecidableEq J] (x : I → ℝ) (y : J → ℝ) :
    diagonal (fun z : I × J => x z.1 + y z.2) = apart (diagonal x) (diagonal y) := by
  rw [apart,← diagonal_one,← diagonal_one,ten_diag,ten_diag,← diagonal_add]
  simp

omit [DecidableEq V] [DecidableEq W] in
theorem sum_cost :
    rel (stack S V W) (diagonal Transition.cost) =
      apart (diagonal Transition.cost) (diagonal Transition.cost) := by
  rw [rel_diagonal,← diagonal_pair]
  congr 1;funext i
  rw [Transition.cost,sum_cut]
  rfl

omit [DecidableEq V] [DecidableEq W] in
theorem sum_bias (h : ℝ) :
    rel (stack S V W) (diagonal (Transition.bias h)) =
      apart (diagonal (Transition.bias h)) (diagonal (Transition.bias h)) := by
  rw [rel_diagonal,← diagonal_pair]
  congr 1;funext i
  rw [Transition.bias,sum_cut,mul_add]
  rfl

theorem disconnected :
    rel (stack S V W) (body S (blocks g k) (both a b)) =
      apart (body S g a) (body S k b) := by
  rw [body,rel_minus,rel_minus,rel_scale,rel_scale,inner_flow,sum_cost,sum_bias]
  simp only [body,apart,smul_add,sub_left,sub_right,scale_left,scale_right]
  abel

end Join
end HH

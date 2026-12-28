module

public import Holstein.BendRoad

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
variable (S : Trial ρ₀) (g : E → V × V) (q : E → ℂ) (z : V → Sew.Tag)


omit [Fintype X] [DecidableEq X] in
theorem par_real (p : X → ℝ) (A : Op X) :
    twist (fun i => (p i:ℂ)) (complexify A) = complexify (twist p A) := by
  ext i j;simp only [twist_at,complexify,map_apply,Complex.ofReal_mul]

theorem par_arrow (o p : Layout X) (x y : X) (r γ : Bool) :
    twist (Sew.factor o p) (arrow K o x y r γ) = arrow K p x y r γ := by
  cases r <;> simp only [arrow,ite_true,Bool.false_eq_true,ite_false,twist_mul (fac_sq o p),
    twist_T,flip_mode]

omit [Fintype X] [DecidableEq X] in
theorem par_scale (p : X → ℂ) (r : ℝ) (A : COp X) :
    twist p (r • A) = r • twist p A := by
  ext i j;simp only [twist_at,Matrix.smul_apply,mul_smul_comm]

theorem par_matrix (o p : Layout (Atom V S.m)) :
    twist (fun i => (Sew.factor o p i:ℂ)) (matrix S g q o) = matrix S g q p := by
  simp only [matrix,par_scale,twist_add,twist_scalar,sumHop,channel,changeHop,
    twist_sum,par_real,par_arrow,flip_body]

theorem any_layout (o : Layout (Atom V S.m)) :
    entry S g q z = trace (Sew.pad S z * NormedSpace.exp (matrix S g q o)) := by
  let P (i : Space S V) := (Sew.factor (seq _) o i:ℂ)
  have h (i) : P i * P i = 1 := by simp only [P,← Complex.ofReal_mul,fac_sq,Complex.ofReal_one]
  have a : twist P (Sew.pad S z) = Sew.pad S z := by
    apply twist_fixed h
    intro i j e
    unfold P Sew.factor
    rw [Sew.pad_even (R:=S) (z:=z) e]
  have d := twist_trace h (Sew.pad S z) (matrix S g q (seq _))
  rw [a,show twist P (matrix S g q (seq _)) = matrix S g q o from par_matrix S g q _ _] at d
  exact d.symm

end Bend
end HH

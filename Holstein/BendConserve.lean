module

public import Holstein.BendPair

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bend

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join

open Period
variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (g : E → V × V) (q : E → ℂ) (z : V → Sew.Tag)


theorem arrow_zero (o : Layout W) (x y : W) (r γ : Bool) {i j : State W K}
    (h : numberQ i ≠ numberQ j) : arrow K o x y r γ i j = 0 := by
  cases r <;> exact Marks.hop_same o _ _ γ h

theorem holds (o : Layout (Atom V S.m)) {i j : Space S V}
    (h : numberQ i ≠ numberQ j) : matrix S g q o i j = 0 := by
  simp only [matrix,Matrix.add_apply,Matrix.smul_apply,sumHop,channel,changeHop,Matrix.sum_apply,
    complexify,map_apply,Marks.fixed _ _ _ _ _ h,arrow_zero o _ _ _ _ h,
    Complex.ofReal_zero,smul_zero,sum_const_zero,zero_add]

theorem commute_num (f : X → ℝ) (M : COp X)
    (a : ∀ i j, f i ≠ f j → M i j = 0) :
    Commute (diagonal (fun x => (f x:ℂ))) M := by
  unfold Commute SemiconjBy
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases e : f i = f j
  · rw [e,mul_comm]
  rw [a _ _ e,mul_zero,zero_mul]

theorem conserved (o : Layout (Atom V S.m)) {i j : Space S V}
    (h : NormedSpace.exp (matrix S g q o) i j ≠ 0) :
    numberQ i = numberQ j := by
  have b := (commute_num numberQ _ (fun _ _ => holds S g q o)).exp_right.eq
  have d := congrArg (fun M => M i j) b
  simp only [diagonal_mul,mul_diagonal] at d
  rw [mul_comm (NormedSpace.exp (matrix S g q o) i j)] at d
  exact Complex.ofReal_injective (mul_right_cancel₀ h d)

end Bend
end HH

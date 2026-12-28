module

public import Holstein.SprigMove

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Sprig

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join Period Bend
variable {ρ₀ : Option Bool}
variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (g : E → V × V) (q : E → ℂ) (z : V → Sew.Tag)

def Carries (p : W → ℝ) (A B : COp (State W K)) :=
  ∀ i j, A i j * dial p j = dial p i * B i j

variable {p : W → ℝ} {A B U T : COp (State W K)}

omit [DecidableEq W] in
theorem Carries.plus (a : Carries p A B) (b : Carries p U T) :
    Carries p (A+U) (B+T) := by
  intro i j
  simp only [Matrix.add_apply,add_mul,mul_add,a i j,b i j]

omit [DecidableEq W] in
theorem Carries.minus (a : Carries p A B) (b : Carries p U T) :
    Carries p (A-U) (B-T) := by
  intro i j
  simp only [Matrix.sub_apply,sub_mul,mul_sub,a i j,b i j]

omit [DecidableEq W] in
theorem Carries.scale (a : Carries p A B) (t : ℝ) :
    Carries p (t • A) (t • B) := by
  intro i j
  simp only [Matrix.smul_apply,smul_mul_assoc,mul_smul_comm,a i j]

omit [DecidableEq W] in
theorem carries_sum {f g : E → COp (State W K)} (a : ∀ i, Carries p (f i) (g i)) :
    Carries p (∑ i, f i) (∑ i, g i) := by
  intro i j
  simp only [Matrix.sum_apply,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun e _ => a e _ _

omit [DecidableEq W] in
theorem carries_diag (p : W → ℝ) (f : State W K → ℝ) :
    Carries p (complexify (diagonal f)) (complexify (diagonal f)) := by
  intro i j
  by_cases a : i = j
  · rw [a,mul_comm]
  simp [complexify,a]

theorem Carries.heat (a : Carries p A B) :
    Carries p (NormedSpace.exp A) (NormedSpace.exp B) := by
  let D : COp (State W K) := diagonal (dial p)
  have h : A*D = D*B := by ext i j;unfold D;rw [mul_diagonal,diagonal_mul,a i j]
  intro i j
  have k := congrArg (fun M => M i j) (Product.heat_pass h)
  simpa only [D,mul_diagonal,diagonal_mul] using k

end Sprig
end HH

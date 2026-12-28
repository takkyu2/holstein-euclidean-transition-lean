module

public import Holstein.Swap

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


open Word
variable {X : Type} [Fintype X] [DecidableEq X]


def pairZ (s : Spins X) : ℝ × ℝ :=
  ((∑ x, -sign (s (false,x))) / size X, (∑ x, -sign (s (true,x))) / size X)
def chargeRead (g : ℝ × ℝ → ℝ) (p : Point) := g (p.1.1,p.2.1)
def readOp (X : Type) [Fintype X] [DecidableEq X] (g : ℝ × ℝ → ℝ) :=
  diagonal (fun s : Spins X => g (pairZ s))
def reading (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) (M : Op (Spins X)) :=
  let A := EndTrace.completeCell X (size X * J * h)
  trace (kernel A (spinBeta X c) * M) / part A (spinBeta X c)

theorem pull_trace {I K : Type} [Fintype I] [Fintype K] (e : I ≃ K) (M : Op K) :
    trace (pull e M) = trace M := Equiv.sum_comp e (fun i => M i i)

theorem as_trace (M : Op (Spins X)) (c h : ℝ) :
    reading X c h M =
      trace (kernel (pulled X h) (spinBeta X c) * pull (join X) M) /
        part (pulled X h) (spinBeta X c) := by
  rw [reading,pulled,EndTrace.completeCell,← pull_kernel _ (spin_sym ..),← pull_mul,pull_trace,pull_part _ (spin_sym ..)]

theorem commute_rot (g : ℝ × ℝ → ℝ) :
    basis X * pull (join X) (readOp X g) = pull (join X) (readOp X g) * basis X := by
  have d : pull (join X) (readOp X g) = diagonal
      (fun i : Double X => chargeRead g (point i)) := by
    ext i j
    simp only [pull_app,readOp,diagonal_apply,(join X).injective.eq_iff]
    rfl
  rw [d]
  refine commute_charge _ fun i j q => ?_
  obtain ⟨l,r⟩ := basis_z q
  simp only [point,chargeRead,bloch,l,r]

theorem diag_trace (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) (g : ℝ × ℝ → ℝ) :
    reading X c h (readOp X g) = observe X c h (chargeRead g) := by
  rw [as_trace]
  let M := pull (join X) (readOp X g)
  let K := kernel (pulled X h) (spinBeta X c)
  have z : trace (K * M) = trace (rot (basis X) K * M) := by
    have m : basis X * M = M * basis X := commute_rot _
    have f : rot (basis X) (K * M) = rot (basis X) K * M := by
      rw [rot_mul (basis_ortho X),show rot (basis X) M = M by
        rw [rot,m,Matrix.mul_assoc,(basis_ortho X).right,mul_one]]
    rw [← f,rot,trace_mul_cycle,(basis_ortho X).left,one_mul]
  have d : M = diagonal (fun i : Double X => chargeRead g (point i)) := by
    ext i j
    simp only [M,pull_app,readOp,diagonal_apply,(join X).injective.eq_iff];rfl
  change trace (K*M) / _ = _
  rw [z,d,trace,Finset.sum_div,observe,onGrid]
  exact sum_congr rfl fun i _ => by rw [diag_apply,mul_diagonal,sample_exact,div_mul_eq_mul_div]

end Macro
end HH

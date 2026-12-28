module

public import Holstein.TransferLayer

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Transition

open Word Matrix Heat Flow EndTrace Bridge Schur

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] {K : ℕ}
    {g : E → Link W} {T : Op (State W K)}


def benefit (e : Link W) : Op (Low W) := of fun s t =>
  if outside e s t ∧ active e s ∧ active e t then
    2 * e.scale^2 * (if s e.x = t e.x then Δ*J else J) else 0

def reduction (g : E → Link W) (h : ℝ) : Op (Low W) :=
  -(∑ i, benefit (g i)) - diagonal (fun s => h * axialQ s)

theorem earned_limit (e : Link W) (s t : Low W) :
    Tendsto (fun K => earned K e s t) atTop (𝓝 (benefit e s t)) := by
  simp only [earned,benefit,of_apply]
  split
  · exact (virtual_tendsto _ _).const_mul _
  exact tendsto_const_nhds

theorem symm_reduction (g : E → Link W) (h : ℝ) : (reduction g h)ᵀ = reduction g h := by
  have b (e : Link W) : (benefit e)ᵀ = benefit e := by
    ext s t
    have k : outside e t s ↔ outside e s t := by
      simp only [off]
      exact ⟨fun a i b c => (a i b c).symm,fun a i b c => (a i b c).symm⟩
    simp only [benefit,transpose_apply,of_apply,k,show active e t ∧ active e s ↔ active e s ∧ active e t from and_comm,
      show t e.x = s e.x ↔ s e.x = t e.x from eq_comm]
  simp only [reduction,transpose_sub,transpose_neg,transpose_sum,diagonal_transpose,b]

theorem result_matrix (g : E → Link W) (r : Simple g) (h : ℝ)
    (T : ∀ K, Op (State W K)) (c : ∀ K, Columns g (T K)) (a : ∀ K, (T K)ᵀ = T K) :
    Tendsto (fun K => effective (atomic (T K) h)) atTop (𝓝 (reduction g h)) := by
  refine tendsto_pi_nhds.mpr fun s => tendsto_pi_nhds.mpr fun t => ?_
  simp only [project (c _) r (a _),reduction,Matrix.sub_apply,Matrix.neg_apply,
    Matrix.sum_apply,diagonal_apply]
  exact (tendsto_finsetSum _ (fun i _ => earned_limit (g i) s t)).neg.sub_const _

end Transition
end HH

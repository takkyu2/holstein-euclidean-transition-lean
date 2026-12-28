module

public import Holstein.TransferGain

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Transition

open Word Matrix Heat Flow EndTrace Bridge Schur

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] {K : ℕ}
    {g : E → Link W} {T : Op (State W K)}


def atomic (T : Op (State W K)) (h : ℝ) : Layer (State W K) (Low W) where
  e := ⟨ground K,ground_inj _⟩
  E := cost
  T := T
  Q := bias h

def budget (W : Type) [Fintype W] (h C : ℝ) := max 1 (max C (|h| * size W))

theorem bias_bound (W : Type) [Fintype W] (K : ℕ) (h : ℝ) (z : State W K) :
    |bias h z| ≤ |h| * size W := by
  rw [bias,abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans ?_) (abs_nonneg _)
  calc
    _ ≤ ∑ _ : W, (1:ℝ) := sum_le_sum fun i _ => by unfold charge;split <;> simp
    _ = _ := by simp [size]

theorem valid (c : Columns g T) (t : Tᵀ = T) {C : ℝ} (b : Bnd T C) (h : ℝ) :
    Gap (atomic T h) (budget W h C) := by
  refine ⟨le_max_left ..,ground_cost K,fun i j => gap i j,forbid c,t,
    b.mono (le_max_of_le_right (le_max_left ..)),?_⟩
  apply Bnd.diag (zero_le_one.trans (le_max_left ..))
  exact fun i => (bias_bound W K h i).trans (le_max_of_le_right (le_max_right ..))

theorem project (c : Columns g T) (r : Simple g) (a : Tᵀ = T) (h : ℝ) (s t : Low W) :
    effective (atomic T h) s t = -(∑ i, earned K (g i) s t) -
      if s = t then h * axialQ s else 0 := by
  have f (z : State W K) : T (ground K s) z = T z (ground K s) := by
    exact congrArg (fun M => M z (ground K s)) a
  have base : bias h (ground K s) = h * axialQ s := by simp [bias,axialQ,ground,charge,vac]
  simp only [effective,Schur.resol,atomic,submatrix_apply,Matrix.sub_apply,Matrix.neg_apply,
    diagonal_apply,Function.Embedding.coeFn_mk,
    (ground_inj K).eq_iff,base]
  rw [Matrix.mul_apply]
  congr 2
  have q := c t (fun z => T z (ground K s) / cost z)
  simp only [return_entry c r,hit_cost,earn] at q
  rw [← q]
  refine sum_congr rfl fun z _ => ?_
  rw [f,diagonal_mul,div_eq_mul_inv];ring

end Transition
end HH

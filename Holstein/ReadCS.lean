module

public import Holstein.ReadState

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Moment

open Matrix Heat Flow Word Macro Transport EndTrace

variable {X : Type} [Fintype X] [DecidableEq X]

variable {c h : ℝ} {A B M : Op (Spins X)}

theorem read_one (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) : reading X c h 1 = 1 := by
  simp only [reading,completeCell,Matrix.mul_one,kernel_trace (spin_sym ..)]
  exact div_self (part_pos ..).ne'

theorem read_scale (c h a : ℝ) (A : Op (Spins X)) :
    reading X c h (a • A) = a * reading X c h A := by
  simp only [reading,mul_smul_comm,trace_smul,smul_eq_mul,mul_div_assoc]

theorem read_T (c h : ℝ) (A : Op (Spins X)) :
    reading X c h Aᵀ = reading X c h A := by simp only [read_raw,ev_T]

theorem read_positive (c h : ℝ) (A : Op (Spins X)) :
    0 ≤ reading X c h (Aᵀ * A) := by
  rw [read_raw]
  refine sum_nonneg fun i _ => mul_nonneg (prob_pos ..).le ?_
  rw [ev_mul,transpose_transpose,← mass_dot]
  exact mass_nonneg _

theorem read_square (c h : ℝ) (a : Bnd A 1) (B : Op (Spins X)) :
    (reading X c h (A*B))^2 ≤ reading X c h (Bᵀ * B) := by
  let t := reading X c h (A * B)
  have g : reading X c h (A * Aᵀ) ≤ 1 :=
    (le_abs_self _).trans ((read_norm (a.mul a.T) _ _).trans (by norm_num))
  have p := read_positive c h (B - t • Aᵀ)
  rw [transpose_sub,transpose_smul,transpose_transpose,sub_mul,mul_sub,mul_sub,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
    show Bᵀ * Aᵀ = (A * B)ᵀ from (transpose_mul ..).symm] at p
  simp only [read_sub,read_scale,read_T] at p
  change t^2 ≤ _
  unfold t at *
  nlinarith [mul_le_mul_of_nonneg_left g (sq_nonneg (reading X c h (A*B)))]

end Moment
end HH

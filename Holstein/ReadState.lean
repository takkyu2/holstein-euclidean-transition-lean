module

public import Holstein.UniformTime

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Moment

open Matrix Heat Flow Word Macro Transport EndTrace


variable {I : Type} [Fintype I] [DecidableEq I] {H U : Op I}

omit [DecidableEq I] in
theorem trace_mix (U A : Op I) (a : Vec I) :
    trace (mix U a * A) = ∑ i, a i * ev (U i) A := by
  rw [← hs_mix]
  have g : trace (mix U a * A) = hs (mix U a)ᵀ A := by
    simp only [trace,diag_apply,Matrix.mul_apply,hs,dotProduct,transpose_apply]
    rw [sum_comm]
  rw [g,mix_even]

theorem kernel_mean (d : Hᵀ = H) (β : ℝ) (A : Op I) :
    trace (kernel H β * A) / Macro.part H β =
      ∑ i, Heat.prob H (Flow.frame H) β i * ev (Flow.frame H i) A := by
  rw [kernel_mix d (complete d),trace_mix,Finset.sum_div]
  exact sum_congr rfl fun _ _ => (div_mul_eq_mul_div ..).symm

variable {X : Type} [Fintype X] [DecidableEq X]

variable {c h : ℝ} {A B M : Op (Spins X)}

abbrev cell (X : Type) [Fintype X] [DecidableEq X] (h : ℝ) :=
  completeCell X (size X * J * h)
def see (M : Op (Spins X)) := rot (basis X) (pull (join X) M)

theorem see_mul (A B : Op (Spins X)) : see (A * B) = see A * see B := by
  rw [see,pull_mul,rot_mul (basis_ortho X)];rfl
theorem see_add (A B : Op (Spins X)) : see (A+B) = see A + see B :=
  rot_add ..
theorem see_sub (A B : Op (Spins X)) : see (A-B) = see A - see B := rot_sub ..
theorem see_scale (a : ℝ) (A : Op (Spins X)) : see (a • A) = a • see A := rot_scale ..
theorem see_T (A : Op (Spins X)) : see Aᵀ = (see A)ᵀ := rot_T ..
theorem see_one (X : Type) [Fintype X] [DecidableEq X] :
    see (X:=X) 1 = 1 := by rw [see,pull_one,rot_one (basis_ortho X)]

theorem read_raw (A : Op (Spins X)) (c h : ℝ) :
    reading X c h A = ∑ i, Heat.prob (cell X h) (Flow.frame (cell X h)) (spinBeta X c) i *
      ev (Flow.frame (cell X h) i) A := kernel_mean (spin_sym ..) _ _

theorem read_space (A : Op (Spins X)) (c h : ℝ) :
    reading X c h A = gibbs c h (fun y => ev y (see A)) := by
  rw [as_trace,kernel_mean (pulled_T ..)]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (ev_rot (basis_ortho X) _ _)

theorem read_diag {f : Vec (Double X)} (a : see A = diagonal f) (c h : ℝ) :
    reading X c h A = onGrid c h f := by
  rw [read_space,a,← grid_avg]
  simp only [ev_diag]

theorem read_sub (c h : ℝ) (A B : Op (Spins X)) :
    reading X c h (A-B) = reading X c h A - reading X c h B := by
  simp only [read_raw,ev_sub,mul_sub,sum_sub_distrib]

theorem read_add (c h : ℝ) (A B : Op (Spins X)) :
    reading X c h (A+B) = reading X c h A + reading X c h B := by
  simp only [read_raw,ev_add,mul_add,sum_add_distrib]

theorem read_norm {C : ℝ} (v : Bnd A C) (c h : ℝ) : |reading X c h A| ≤ C := by
  have k : Resolves (cell X h) (Flow.frame (cell X h)) := complete (spin_sym ..)
  rw [read_raw]
  apply (abs_sum_le_sum_abs ..).trans
  rw [← one_mul C,← prob_sum (cell X h) (Flow.frame (cell X h)) (spinBeta X c),Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_pos (prob_pos ..)]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [k.1.mass_eq,mul_one] using v.expect (Flow.frame (cell X h) i)) (prob_pos ..).le

end Moment
end HH

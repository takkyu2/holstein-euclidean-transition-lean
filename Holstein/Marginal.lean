module

public import Holstein.WeakCell

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


open Word

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    {A U : Op I}

def part (A : Op I) (b : ℝ) := Z A (Flow.frame A) b

theorem part_pos [Nonempty I] (A : Op I) (b : ℝ) : 0 < part A b := Z_pos ..

theorem kernel_mix (a : Aᵀ = A) (u : Resolves A U) (b : ℝ) :
    kernel A b = mix U (weight A U b) := by rw [kernel_by a u,mix_eq]

theorem kernel_trace (a : Aᵀ = A) (b : ℝ) : trace (kernel A b) = part A b := by
  have q := complete a
  rw [kernel_by a q,trace_mul_cycle,q.1.right,one_mul,trace_diagonal]
  rfl

theorem pull_part (e : I ≃ K) {A : Op K} (a : Aᵀ = A) (b : ℝ) :
    part (pull e A) b = part A b := by
  have v : (pull e A)ᵀ = pull e A := by rw [← pull_T,a]
  exact le_antisymm
    (mono_Z a (complete a) (complete v).1 e e.injective (fun _ _ => rfl) b)
    (mono_Z v (complete v) (complete a).1 e.symm e.symm.injective (fun i j => by simp) b)

theorem pull_kernel (e : I ≃ K) {A : Op K} (a : Aᵀ = A) (b : ℝ) :
    pull e (kernel A b) = kernel (pull e A) b := by
  have v : (pull e A)ᵀ = pull e A := by rw [← pull_T,a]
  have q := root_dist e.injective (fun i j => show A (e i) (e j) = pull e A i j from rfl)
    (complete v).1 (complete a) a (2*b)
  rw [show Z (pull e A) (Flow.frame (pull e A)) (2*b) = Z A (Flow.frame A) (2*b)
    from pull_part e a _,sub_self] at q
  ext i j
  let M := kernel (pull e A) b
  let v (i) := pad e M i - kernel A b i
  have h : mass (v (e i)) ≤ 0 :=
    (single_le_sum (f:=fun x => mass (v x)) (fun _ _ => mass_nonneg _) (mem_univ _)).trans q
  have l : (v (e i) (e j))^2 ≤ 0 :=
    (single_le_sum (f:=fun x => (v (e i) x)^2) (fun _ _ => sq_nonneg _) (mem_univ _)).trans h
  simp only [v,Pi.sub_apply,pad_row e.injective,spread_on e.injective,M] at l
  rw [pull_app]
  nlinarith

theorem rot_diag_entry (U V : Op I) (a : Vec I) (i : I) :
    rot V (mix U a) i i = ∑ j, a j * ((V *ᵥ U j) i)^2 := by
  have g : rot V (mix U a) = mix (U * Vᵀ) a := by
    simp only [rot,mix_eq,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  rw [g,mix,of_apply]
  refine sum_congr rfl fun j _ => ?_
  have t : (U * Vᵀ) j i = (V *ᵥ U j) i := dotProduct_comm (U j) (V i)
  rw [t];ring

variable {X : Type} [Fintype X] [DecidableEq X]


theorem sample_exact (c h : ℝ) (i : Double X) :
    sample c h i =
      rot (basis X) (kernel (pulled X h) (spinBeta X c)) i i / part (pulled X h) (spinBeta X c) := by
  rw [kernel_mix (pulled_T X h) (complete (pulled_T X h)),rot_diag_entry,Finset.sum_div]
  exact sum_congr rfl fun j _ => div_mul_eq_mul_div ..

end Macro
end HH

module

public import Holstein.Fock01
public import Mathlib.Analysis.Complex.PhragmenLindelof

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

abbrev COp (I : Type) := Matrix I I ℂ
def squares {I : Type} [Fintype I] (v : I → ℂ) : ℝ := ∑ i, ‖v i‖^2
def UnitBound {I : Type} [Fintype I] (A : COp I) := ∀ v, squares (A *ᵥ v) ≤ squares v

variable {I : Type} [Fintype I] [DecidableEq I]
    {E : I → ℝ} {A B P Q : COp I} {z : ℂ} {u t : ℝ}

theorem unit_id : UnitBound (1 : COp I) := by intro v; rw [one_mulVec]

omit [DecidableEq I] in
theorem UnitBound.mul (a : UnitBound A) (b : UnitBound B) : UnitBound (A * B) := by
  intro v
  rw [← mulVec_mulVec]
  exact (a _).trans (b _)

theorem UnitBound.entry (a : UnitBound A) (i j : I) : ‖A i j‖ ≤ 1 := by
  have r := a (Pi.single j 1)
  rw [squares,squares,mulVec_single_one] at r
  have p : ∑ k : I, ‖(Pi.single j 1 : I → ℂ) k‖ ^ 2 = 1 := by
    rw [sum_eq_single j]
    · simp
    · intro i _ h
      simp [h]
    · simp
  rw [p] at r
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [one_pow]
  exact (single_le_sum (f:=fun k => ‖A.col j k‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans r

theorem diag_unit (d : I → ℂ) (h : ∀ i, ‖d i‖ ≤ 1) : UnitBound (diagonal d) := by
  intro v
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal,norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (h _)) _

def ray (E : I → ℝ) (z : ℂ) : COp I :=
  diagonal (fun i => Complex.exp (-z * E i))

theorem ray_add (E : I → ℝ) (z w : ℂ) : ray E (z+w) = ray E z * ray E w := by
  rw [ray,ray,ray,diagonal_mul_diagonal]
  simp only [neg_add,add_mul,Complex.exp_add]

theorem ray_norm (z : ℂ) (d : ℝ) : ‖Complex.exp (-z * d)‖ = exp (-z.re * d) := by
  simp [Complex.norm_exp]

theorem unitary (E : I → ℝ) (h : z.re = 0) : UnitBound (ray E z) := by
  apply diag_unit
  intro i
  rw [ray_norm,h]
  simp

def traceZ (E : I → ℝ) (t : ℝ) := ∑ i, exp (-t*E i)

theorem one_slot (E : I → ℝ) (a : UnitBound P) (b : UnitBound B) (t : ℝ) :
    ‖trace (P * ray E t * B)‖ ≤ traceZ E t := by
  rw [trace_mul_cycle,trace]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  rw [diag_apply,ray,mul_diagonal,norm_mul,ray_norm,Complex.ofReal_re]
  exact mul_le_of_le_one_left (exp_pos _).le ((b.mul a).entry i i)

end Word
end HH

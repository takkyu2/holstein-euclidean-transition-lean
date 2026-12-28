module

public import Holstein.Marginal

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


open Word
variable {I : Type} [Fintype I] [DecidableEq I] {A U : Op I} {z : Vec I}

def Fixed (A U : Op I) (z : Vec I) :=
  Resolves A U ∧ ∀ i j, U i j ≠ 0 → z j = z i

theorem Fixed.diag (a : Fixed A U z) (i : I) :
    diagonal z *ᵥ U i = z i • U i := by
  funext j
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
  by_cases p : U i j = 0
  · simp [p]
  rw [a.2 i j p]

theorem Fixed.energy (a : Fixed A U z) (i : I) (s : ℝ) :
    ev (U i) (A - s • diagonal z) = ev (U i) A - s * z i := by
  rw [ev_sub,ev_smul]
  unfold ev
  rw [a.diag,dotProduct_smul,
    ← mass_dot,a.1.1.mass_eq,smul_eq_mul,mul_one]

theorem Fixed.shift (a : Fixed A U z) (s : ℝ) : Resolves (A - s • diagonal z) U := by
  refine ⟨a.1.1,fun i => ?_⟩
  rw [a.energy,sub_mulVec,smul_mulVec,a.diag,a.1.2,sub_smul,smul_smul]

theorem kernel_field (a : Aᵀ = A) (f : ∀ i j, z i ≠ z j → A i j = 0) (b s : ℝ) :
    kernel (A - s • diagonal z) b = diagonal (fun i => exp (b*s*z i)) * kernel A b := by
  obtain ⟨V,u⟩ := (show ∃ U, Fixed A U z from simultaneous z a f)
  have d : (A - s • diagonal z)ᵀ = A - s • diagonal z := by
    rw [transpose_sub,transpose_smul,diagonal_transpose,a]
  rw [kernel_mix d (u.shift s),kernel_mix a u.1]
  ext i j
  rw [diagonal_mul,mix,mix,of_apply,of_apply,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases q : V k i = 0
  · simp [q]
  rw [u.2 k i q,weight,weight,u.energy,show -b * (ev (V k) A - s * z k) =
    b * s * z k + -b * ev (V k) A by ring,exp_add];ring

theorem kernel_block (a : Aᵀ = A) (f : ∀ i j, z i ≠ z j → A i j = 0) (b : ℝ)
    (i j) (d : z i ≠ z j) : kernel A b i j = 0 := by
  obtain ⟨V,u⟩ := (show ∃ U, Fixed A U z from simultaneous z a f)
  rw [kernel_mix a u.1,mix,of_apply]
  apply sum_eq_zero
  intro k _
  by_cases p : V k i = 0
  · simp [p]
  have q : V k j = 0 := by
    by_contra e;exact d ((u.2 k i p).trans (u.2 k j e).symm)
  simp [q]

theorem commute_charge (V : Op I) (h : ∀ i j, V i j ≠ 0 → z j = z i) :
    V * diagonal z = diagonal z * V := by
  ext i j
  rw [mul_diagonal,diagonal_mul]
  by_cases n : V i j = 0
  · simp [n]
  rw [h i j n,mul_comm]

end Macro
end HH

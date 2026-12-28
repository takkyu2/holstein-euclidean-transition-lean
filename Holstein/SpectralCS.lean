module

public import Holstein.GridCount

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


variable {I : Type} [Fintype I] [DecidableEq I] {Q : Op I} {a b : Vec I}

theorem gram_cross (u : Qᵀ * Q = diagonal a) (v : Q * Qᵀ = diagonal b)
    {i j : I} (h : Q i j ≠ 0) : a j = b i ∧ 0 < a j := by
  have e : Q * diagonal a = diagonal b * Q := by rw [← u,← v,Matrix.mul_assoc]
  have t := congrArg (fun M : Op I => M i j) e
  simp only [mul_diagonal,diagonal_mul] at t
  rw [mul_comm] at t
  refine ⟨mul_right_cancel₀ h t,?_⟩
  rw [← diagonal_apply_eq a j,← u,Matrix.mul_apply]
  simp only [transpose_apply,← sq]
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero h⟩

theorem weighted_prod (u : Qᵀ * Q = diagonal a) (v : Q * Qᵀ = diagonal b) :
    diagonal (fun i => √(√(b i))) * Q * diagonal (fun i => (√(√(a i)))⁻¹) = Q := by
  ext i j
  rw [mul_diagonal,diagonal_mul]
  by_cases h : Q i j = 0
  · simp [h]
  obtain ⟨e,t⟩ := gram_cross u v h
  rw [← e,mul_comm _ (Q i j),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]

theorem spectral_cs (u : Qᵀ * Q = diagonal a) (v : Q * Qᵀ = diagonal b) (x : Vec I) :
    2 * ev x Q ≤ ∑ i, (√(a i) + √(b i)) * (x i)^2 := by
  let r := diagonal (fun i => √(√(b i)))
  let s := diagonal (fun i => (√(√(a i)))⁻¹)
  have g : (r *ᵥ x) ⬝ᵥ (Q *ᵥ (s *ᵥ x)) = ev x Q := by
    have h := ev_mul x r (Q * s)
    rw [← Matrix.mul_assoc,show r * Q * s = Q from weighted_prod u v,
      show rᵀ = r from diagonal_transpose _,← mulVec_mulVec] at h
    exact h.symm
  have w : mass (Q *ᵥ (s *ᵥ x)) = ∑ i, √(a i) * (x i)^2 := by
    have q := ev_mul (s *ᵥ x) Qᵀ Q
    rw [u,ev_diag,transpose_transpose,← mass_dot] at q
    rw [← q]
    refine sum_congr rfl fun i _ => ?_
    have p : 0 ≤ a i := by
      rw [← diagonal_apply_eq a i,← u,Matrix.mul_apply]
      exact sum_nonneg fun _ _ => mul_self_nonneg _
    rw [show (s *ᵥ x) i = (√(√(a i)))⁻¹ * x i from mulVec_diagonal ..,
      mul_pow,inv_pow,sq_sqrt (sqrt_nonneg _),← mul_assoc,
      show a i * (√(a i))⁻¹ = √(a i) by
        by_cases q : a i = 0
        · simp [q]
        rw [← div_eq_mul_inv,div_eq_iff (by positivity),← sq,sq_sqrt p]]
  have z : mass (r *ᵥ x) = ∑ i, √(b i) * (x i)^2 := by
    simp only [mass,r,mulVec_diagonal,mul_pow,sq_sqrt (sqrt_nonneg _)]
  have k := mass_nonneg (r *ᵥ x - Q *ᵥ (s *ᵥ x))
  rw [mass_dot,sub_dotProduct,dotProduct_sub,dotProduct_sub,← mass_dot,← mass_dot,
    dotProduct_comm (Q *ᵥ (s *ᵥ x)),g,w,z] at k
  simp only [add_mul,sum_add_distrib]
  linarith

end Macro
end HH

module

public import Holstein.PhysicalWord

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat Flow

variable {I : Type} [Fintype I] [DecidableEq I] {A U V : Op I}

theorem root_permute (e : I ≃ I) (m : ∀ i j, A (e i) (e j) = A i j)
    (a : Aᵀ = A) (u : Resolves A U) (v : Resolves A V)
    (β : ℝ) (i j : I) : root A V β (e i) (e j) = root A U β i j := by
  have h := root_dist e.injective m u.1 v a β
  rw [Z_eq a u v,sub_self] at h
  let R (k : I) := pad e (root A U β) k - root A V β k
  have b : mass (R (e i)) ≤ 0 :=
    (single_le_sum (f:=fun k => mass (R k)) (fun _ _ => mass_nonneg _) (mem_univ (e i))).trans h
  have c : (R (e i) (e j))^2 ≤ 0 :=
    (single_le_sum (f:=fun k => (R (e i) k)^2) (fun _ _ => sq_nonneg _) (mem_univ (e j))).trans b
  simp only [R,Pi.sub_apply,pad_row e.injective,spread_on e.injective] at c
  nlinarith

def kernel (A : Op I) (t : ℝ) := root A (frame A) (2*t)

theorem kernel_by (a : Aᵀ = A) (u : Resolves A U) (t : ℝ) :
    kernel A t = Uᵀ * diagonal (weight A U t) * U := by
  have h : kernel A t = root A U (2*t) :=
    Matrix.ext fun i j => root_permute (Equiv.refl I) (fun _ _ => rfl) a u (complete a) _ i j
  rw [h,root,mix_eq,show 2*t/2 = t by ring]

theorem kernel_zero (a : Aᵀ = A) : kernel A 0 = 1 := by
  rw [kernel_by a (complete a)]
  rw [show weight A (frame A) 0 = fun _ => 1 from funext fun i => by simp [weight],
    diagonal_one,Matrix.mul_one]
  exact (complete a).1.left

theorem kernel_mul (a : Aᵀ = A) (t s : ℝ) : kernel A t * kernel A s = kernel A (t+s) := by
  have u := complete a
  simp only [kernel_by a u,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (frame A),u.1.right,one_mul,← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]
  rw [show weight A (frame A) (t+s) = fun i => weight A (frame A) t i * weight A (frame A) s i
    from funext fun i => by rw [weight,weight,weight,← Real.exp_add];congr 1; ring]

theorem present_mul (a : Ortho U) (B C : COp I) :
    present U (B*C) = present U B * present U C := by
  simp only [present,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (complexify Uᵀ),← cMul,a.left,cIdentity,one_mul]

theorem present_id (a : Ortho U) : present U 1 = 1 := by
  rw [present,mul_one,← cMul,a.right,cIdentity]

theorem present_trace (a : Ortho U) (B : COp I) : trace (present U B) = trace B := by
  rw [present,trace_mul_cycle,← cMul,a.left,cIdentity,one_mul]

theorem present_kernel (a : Aᵀ = A) (u : Resolves A U) (t : ℝ) :
    present U (complexify (kernel A t)) = ray (levels A U) t := by
  rw [present,← cMul,← cMul,kernel_by a u,← Matrix.mul_assoc,← Matrix.mul_assoc,
    u.1.right,one_mul,Matrix.mul_assoc,u.1.right,mul_one]
  ext i j
  by_cases h : i = j
  · subst j
    simp [ray,complexify,weight,levels,Complex.ofReal_exp]
  · simp [ray,complexify,h]

end Word
end HH

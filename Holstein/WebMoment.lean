module

public import Holstein.WebBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Web

open Phase

open scoped Classical
variable {I V : Type} {R : I → Finset V} {A B C : Finset I} {i j k : V} {a : I}
variable {X : Type} [Fintype X] {p : Dist X} {live : X → Finset I} {cost : I → ℝ}
variable [Fintype I] [DecidableEq I]

def raised (live : X → Finset I) (b : I → ℝ) (x : X) (a : I) :=
  if a ∈ live x then b a else 0

omit [Fintype X] [Fintype I] in
theorem prod_raised (b : I → ℝ) (live : X → Finset I) (x : X) (A : Finset I) :
    ∏ a ∈ A, raised live b x a = if A ⊆ live x then ∏ a ∈ A, b a else 0 := by
  split
  · next h => exact prod_congr rfl fun a v => ite_eq_left (h v)
  next h =>
    obtain ⟨a,g,t⟩ := not_subset.mp h
    exact prod_eq_zero g (ite_eq_right t)

theorem moment (h : Sparse p live cost) (g : ∀ a, 0 ≤ cost a)
    (b : I → ℝ) (n : ∀ a, 0 ≤ b a) :
    p.avg (fun x => ∏ a, (1 + raised live b x a)) ≤ exp (∑ a, cost a * b a) := by
  have s (A : Finset I) :
      p.avg (fun x => ∏ a ∈ A, raised live b x a) ≤ ∏ a ∈ A, cost a * b a := by
    have r (x : X) : (∏ a ∈ A, raised live b x a) =
        (∏ a ∈ A, b a) * (if A ⊆ live x then (1:ℝ) else 0) := by
      rw [prod_raised];split <;> simp
    simp_rw [r,p.scale]
    rw [prod_mul_distrib,mul_comm]
    have z : p.avg (fun x => if A ⊆ live x then (1:ℝ) else 0) = p.prob (fun x => A ⊆ live x) := by
      exact p.eq fun x _ => by split_ifs <;> rfl
    rw [z]
    exact mul_le_mul_of_nonneg_right (h A) (prod_nonneg fun _ _ => n _)
  have y (a : I) : 1 + cost a * b a ≤ exp (cost a * b a) := by
    rw [add_comm];exact add_one_le_exp _
  rw [Real.exp_sum]
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun a _ => add_nonneg zero_le_one
    (mul_nonneg (g a) (n a))) (fun a _ => y a))
  simp_rw [add_comm (1:ℝ),Finset.prod_add,prod_const_one,mul_one]
  rw [p.sum]
  exact sum_le_sum fun A _ => s A

end Wall.Web
end HH

module

public import Holstein.WebPressure
public import Holstein.WebExponential

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Web

open Phase

open scoped Classical
variable {I V : Type} {R : I → Finset V} {A B C : Finset I} {i j k : V} {a : I}
variable [Fintype I] [DecidableEq V] {cost : I → ℝ}

def Reserve (R : I → Finset V) (cost : I → ℝ) (price : I → ℝ) :=
  ∀ i, (∑ a ∈ touch R i, cost a * exp (price a)) ≤ 1/1000

theorem limited [Fintype V] (R : I → Finset V) (b : I → ℝ) :
    ∑ a, (R a).card * b a = ∑ i, ∑ a ∈ touch R i, b a := by
  simp only [touch,sum_filter]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have t : (R a).card * b a = ∑ _ ∈ univ.filter (· ∈ R a), b a := by
    rw [show univ.filter (· ∈ R a) = R a by ext;simp,sum_const,nsmul_eq_mul]
  rw [t,sum_filter]
  exact sum_congr rfl fun i _ => by split_ifs <;> rfl

variable [Fintype V] {price : I → ℝ}

theorem region_cost {L : ℝ} (g : ∀ a, 0 ≤ cost a) (l : 0 < L)
    (m : Reserve R cost price) (r : I → ℝ)
    (a : ∀ i, r i*L ≤ (R i).card) (v : ∀ i, r i ≤ price i) :
    ∑ a, cost a * (r a * exp (r a)) ≤ size V / L * (1/1000) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ l,sum_mul]
  refine le_trans (b:=∑ i, (R i).card * (cost i * exp (price i))) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    rw [show cost i * (r i * exp (r i)) * L = r i*L*(cost i * exp (r i)) by ring]
    exact mul_le_mul (a i) (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (v i)) (g i))
      (mul_nonneg (g i) (exp_pos _).le) (Nat.cast_nonneg _)
  rw [limited]
  exact (sum_le_sum (s:=univ) fun i _ => m i).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul];rfl)

end Wall.Web
end HH

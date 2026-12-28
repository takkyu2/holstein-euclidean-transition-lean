module

public import Holstein.WebFan

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Web

open Phase

open scoped Classical
variable {I V : Type} {R : I → Finset V} {A B C : Finset I} {i j k : V} {a : I}
variable [Fintype I] [DecidableEq V] {cost : I → ℝ}

variable {G : Gas.Net V} {f : V → ℝ} {price : I → ℝ}

omit [Fintype I] in
theorem fan_pays (h : Gentle G f) (w : Pays R f price)
    (b : i ∈ fan G R a) (l : j ∈ fan G R a) :
    ((fan G R a).card:ℝ)*exp (f i-f j) ≤ exp (price a) := by
  obtain ⟨k,m,s⟩ := G.halo_mem.mp b
  obtain ⟨t,n,v⟩ := G.halo_mem.mp l
  have z : (↑(fan G R a).card:ℝ) ≤ 7*(R a).card := by exact_mod_cast G.halo_size (R a)
  have u : f i-f j ≤ 2+(f k-f t) := by
    linarith only [(abs_le.mp (h k i s)).1,(abs_le.mp (h t j v)).2]
  exact (mul_le_mul z (exp_le_exp.mpr u) (exp_pos _).le (by positivity)).trans (w a k m t n)

omit [Fintype I] in
theorem fan_cost (g : ∀ a, 0 ≤ cost a) (h : Gentle G f) (w : Pays R f price)
    (b : i ∈ fan G R a) :
    ∑ j ∈ fan G R a, cost a * exp (f i - f j) ≤ cost a * exp (price a) := by
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (g a)
  obtain ⟨k,l,q⟩ := exists_max_image (fan G R a) (fun j => exp (f i-f j)) ⟨i,b⟩
  refine (sum_le_sum q).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact fan_pays h w b l

theorem load_bound (g : ∀ a, 0 ≤ cost a) (h : Gentle G f) (w : Pays R f price)
    (v : Reserve R cost price) : Load (fan G R) cost f := by
  intro i
  refine (sum_le_sum fun a t => fan_cost g h w ((on_touch (R:=fan G R)).mp t)).trans ?_
  exact (local_sum G (fun a => mul_nonneg (g a) (exp_pos _).le) v (by norm_num) i).trans
    (by norm_num)

end Wall.Web
end HH

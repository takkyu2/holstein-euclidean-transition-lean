module

public import Holstein.SourceMass

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas.Net

open Wall

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : Net V) {A B C D : Finset V} {i j : V}
open scoped Classical
variable {w : Finset V → ℝ} {z : Finset V → ℂ} {K K' : ℝ}


variable (h : G.Light w) (g : G.distributed z) (p : 0 ≤ K)
    (b : ∀ C, ‖z C‖ ≤ K * dilute^C.card)
include h g p b

theorem cost_step (u : ∀ B ⊆ A.erase i, ‖totalC z B‖ ≤ K' * partition w B)
    (k : 0 ≤ K') : ‖totalC z A‖ ≤ (2*(1+K))*K' * partition w A := by
  have a := (abs_le.mp ((G.healthy h A).2 i)).1
  have r : partition w (A.erase i) ≤ 2 * partition w A := by
    have d : 1/2 ≤ partition w A / partition w (A.erase i) := by
      unfold ratio at a;linarith only [a]
    rw [le_div_iff₀ (G.healthy h _).1] at d
    linarith only [d]
  rw [G.stepC g A i]
  refine (norm_add_le ..).trans ((add_le_add (u _ Subset.rfl) (norm_sum_le ..)).trans ?_)
  have d := mul_le_mul_of_nonneg_left (G.mass_drop h A i) (mul_nonneg p k)
  refine le_trans (b:=K' * partition w (A.erase i) +
    (K*K') * (∑ C ∈ G.clan i A, dilute^C.card * partition w (A \ G.halo C))) ?_ ?_
  · rw [mul_sum]
    refine add_le_add le_rfl (sum_le_sum fun C v => ?_)
    rw [norm_mul,mul_mul_mul_comm K]
    exact mul_le_mul (b _) (u _ (G.partial_subset v)) (norm_nonneg _)
      (mul_nonneg p (pow_nonneg dilute_pos.le _))
  refine (add_le_add le_rfl d).trans ?_
  have q := mul_le_mul_of_nonneg_left r (show 0 ≤ (1+K)*K' by positivity)
  linarith only [q]

end Gas.Net
end HH

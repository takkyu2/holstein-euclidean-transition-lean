module

public import Holstein.ChargeProbe
public import Holstein.SlopeZ

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix Heat Flow

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {A U : Op I}

omit [Nonempty I] in
theorem nonnegative_kernel (a : Aᵀ = A) (β : ℝ) (i : I) :
    0 ≤ kernel A β i i := by
  rw [Macro.kernel_mix a (complete a),Heat.mix,of_apply]
  exact sum_nonneg fun j _ => by
    rw [mul_assoc,← sq]
    exact mul_nonneg (exp_pos _).le (sq_nonneg _)

theorem trace_average (a : Aᵀ = A) (r : Resolves A U) (β : ℝ) (f : I → ℝ) :
    (∑ i, f i * kernel A β i i) / Macro.part A β =
      Heat.average A U β (fun j => ev (U j) (diagonal f)) := by
  have z : Macro.part A β = Heat.Z A U β := Z_eq a (complete a) r β
  rw [z,div_eq_iff (Z_pos ..).ne',normalize_trace,← hs_mix,← Macro.kernel_mix a r,
    hs]
  refine sum_congr rfl fun i _ => ?_
  simp [dotProduct,diagonal_apply,mul_comm]

theorem sample_comparison (d m L K : ℕ) [NeZero m] [NeZero L] (t β μ : ℝ)
    {f g : Basis (Index d m L) K → ℝ} (a : ∀ x, f x ≤ g x) :
    sampleAt d m L t β μ K f ≤ sampleAt d m L t β μ K g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (a x) (nonnegative_kernel (ham_sym ..) _ _)) (Macro.part_pos ..).le

end Z8
end HH

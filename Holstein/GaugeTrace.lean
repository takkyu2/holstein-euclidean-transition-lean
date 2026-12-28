module

public import Holstein.GaugeForm

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Gauge

open Word Matrix Product Heat Flow Macro Transport

variable {I : Type} [Fintype I] [DecidableEq I] {A H U F : Op I} {p : I → ℝ} {a β : ℝ}


theorem present_exp [Nonempty I] (u : Ortho U) (C : COp I) :
    NormedSpace.exp (present U C) = present U (NormedSpace.exp C) := by
  have t : present U C * complexify U = complexify U * C := by
    rw [present,Matrix.mul_assoc,← cMul,u.left,cIdentity,Matrix.mul_one]
  have h := congrArg (fun D => D * complexify Uᵀ) (heat_pass t)
  rw [Matrix.mul_assoc,← cMul,u.right,cIdentity,Matrix.mul_one] at h
  exact h

theorem relative [Nonempty I] (s : Hᵀ = H) (b : Bnd F 1)
    (h : ∀ v, ev v A ≤ ev v ((-β) • H) + a * mass v) :
    ‖trace (complexify F * NormedSpace.exp (complexify A))‖ ≤ exp a * Macro.part H β := by
  have u := complete s
  have q (v) : form (coord (frame H) A) v ≤
      -(∑ i, spec H (frame H) β i * ‖v i‖^2) + a*squares v := by
    rw [← form_base,← diagonalization u]
    exact compare_rot u.1 h v
  have t := trace_bound _ (coord_unit u.1 b) q
  rw [spec_trace,← present_coord,← present_coord,present_exp u.1,← present_mul u.1,
    present_trace u.1] at t
  exact t

end Gauge
end HH

module

public import Holstein.GaugeEnergy
public import Holstein.GaugeAnnihilation
public import Holstein.PairNorm

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Gauge

open Word Matrix Product Heat Flow Macro Transport

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {e : Edge X} {x y : Basis X K} {w : Edge X → ℝ} {t μ β : ℝ}


theorem transfer_formula {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {H U : Op I} (s : Hᵀ = H) (u : Resolves H U) (F : Op I) (β : ℝ) :
    trace (F * kernel H β) / Macro.part H β =
      Heat.average H U β (fun i => ev (U i) F) := by
  rw [show Macro.part H β = Heat.Z _ U β from Z_eq s (complete s) u β,
    div_eq_iff (Z_pos ..).ne',normalize_trace,Macro.kernel_mix s u,← hs_mix]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,hs,dotProduct,Heat.mix,of_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  congr 1
  exact sum_congr rfl fun _ _ => mul_right_comm ..

theorem gauge_pairs [Nonempty X] (p : Site X → ℝ) (g : ∀ e, 0 ≤ w e)
    (h : ∀ e, w e ≠ 0 → |slope p e| ≤ 1) (t₀ : 0 ≤ t) (b : 0 ≤ β) (μ : ℝ)
    {U : Op (Basis X K)} (r : Frame w t U) (i j : Site X) :
    |hotCorrelation w t β μ U true i j| ≤
      exp (16*β*t*cost w p - 2*(p j-p i)) := by
  have z := ((pair_bound K).loc' i).T.mul ((pair_bound K).loc' j)
  rw [one_mul] at z
  have v := estimate (ham_sym ..) z (fun _ _ => route p i j) (perturbed_form p g h t₀ b μ)
  rw [transfer_formula (ham_sym ..) (r.eigen μ)] at v
  simp only [ev_mul,transpose_transpose] at v
  exact v

end Gauge
end HH

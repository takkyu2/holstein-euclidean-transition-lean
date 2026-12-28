module

public import Holstein.GaugeHop

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Gauge

open Word Matrix Product Heat Flow Macro Transport

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {e : Edge X} {x y : Basis X K} {w : Edge X → ℝ} {t μ β : ℝ}


theorem slope_ev (p : Site X → ℝ) (e : Edge X) (v : Vec (Basis X K)) :
    ev v (dress (height p) (JW e (hop K))) =
      cosh (slope p e) * ev v (JW e (hop K)) := by
  let A := JW e (hop K)
  have q : Aᵀ = A := by simp only [A,JW_T,hop_T]
  have h : dress (height p) A + (dress (height p) A)ᵀ =
      (2*cosh (slope p e)) • A := by
    ext x y
    have k : A y x = A x y := congrArg (fun B : Op (Basis X K) => B x y) q
    simp only [Matrix.add_apply,transpose_apply,dress,of_apply,Matrix.smul_apply,smul_eq_mul,k]
    by_cases g : A x y = 0
    · simp [g]
    rw [show height p y - height p x = -(height p x - height p y) by ring,cosh_eq]
    rcases closes p g with l|l
    · rw [l]; ring
    rw [l,neg_neg]; ring
  have y := congrArg (ev v) h
  rw [ev_add,ev_T,ev_smul] at y
  change ev v (dress (height p) A) = cosh (slope p e) * ev v A
  linarith only [y]

theorem cost_cosh {r : ℝ} (h : |r| ≤ 1) : cosh r - 1 ≤ r^2 := by
  rw [cosh_eq]
  linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2,
    (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (show |-r| ≤ 1 by rwa [abs_neg]))).2]

end Gauge
end HH

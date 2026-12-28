module

public import Holstein.OscMoment

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Osc

open Heat Flow Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}

def second (X : Type) [Fintype X] (D t μ β : ℝ) :=
  4*(allowance X D t μ)^2 +
    8*exp ((β-1)*allowance X D t μ+8*vol X) / exp (-β*allowance X D t μ)

theorem heat_second (a : Budget w D) (s : Resolves (ham K w t μ) U)
    (b : 2 ≤ β) :
    Heat.average (ham K w t μ) U β (fun i => squareEnergy (U i)) ≤ second X D t μ β := by
  let A := ham K w t μ
  let C := allowance X D t μ
  have h (i) : weight A U β i * squareEnergy (U i) ≤
      weight A U β i * (4*C^2) + 8*weight A U (β-1) i := by
    have k : -C ≤ ev (U i) A := by
      have j : |cost (U i) - ev (U i) A| ≤ C :=
        atom_control a (s.1.mass_eq i) t μ
      linarith only [cost_nonneg (U i),(abs_le.mp j).2]
    have y : squareEnergy (U i) ≤ 2*(ev (U i) A)^2 + 2*C^2 := square_atom a s i
    refine (mul_le_mul_of_nonneg_left y (weight_pos ..).le).trans ?_
    unfold weight
    linarith only [square_weight (β:=β) k]
  have g := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,← normalize_trace] at g
  have f := Z_bound a s.1 t μ (show 1 ≤ β-1 by linarith)
  have l := floorZ a s (show 0 ≤ β by linarith)
  change _ * Z A U β ≤ Z A U β * (4*C^2) + 8*Z A U (β-1) at g
  rw [mul_comm (Z A U β)] at g
  rw [second,← sub_le_iff_le_add',le_div_iff₀ (exp_pos _)]
  change (Heat.average A U β _ - 4*C^2)*_ ≤ _
  rcases le_total (Heat.average A U β (fun i => squareEnergy (U i))) (4*C^2) with z|z
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z) (exp_pos _).le)
      (by positivity)
  refine (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr z)).trans ?_
  rw [sub_mul]
  exact (sub_le_iff_le_add'.mpr g).trans (mul_le_mul_of_nonneg_left f (by norm_num))

end Osc
end HH

module

public import Holstein.MeshEarly

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Mesh

open Word Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
    {q : List ℝ} {δ x s : ℝ} {n : ℕ}
    {h a f : COp I} {z w : ℂ} {C B ε : ℝ}


theorem scalar_limit (v : ℂ) :
    Tendsto (fun n => (1 + (Product.step n:ℂ)*v)^n) atTop (𝓝 (Complex.exp v)) := by
  rw [Complex.exp_eq_exp_ℂ]
  have a := Product.limit (f:=fun r : ℝ => 1+r • v) (a:=v)
    (by simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add 1)
    (by simp)
  simpa only [Complex.real_smul] using a

theorem real_limit (v : ℝ) :
    Tendsto (fun n => (1 + Product.step n*v)^n) atTop (𝓝 (Real.exp v)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact Product.limit (f:=fun r : ℝ => 1+r • v)
    (by simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add 1)
    (by simp)

variable [Nonempty I]

theorem diff_limit (h a f : COp I) (z w : ℂ) :
    Tendsto (fun n => diff h a f z w [] 0 (Product.step n) n) atTop
      (𝓝 (trace (f * NormedSpace.exp (h+a)) - z*Complex.exp w)) := by
  have c : Continuous (fun x : COp I => trace (f*x)) := by
    simp only [trace,diag_apply]
    fun_prop
  have e := ((c.tendsto _).comp (run_limit h a)).sub ((scalar_limit w).const_mul z)
  refine e.congr (fun n => ?_)
  simp [diff,read,seq,run]

theorem compare (l : control h a f z w δ ε B) (d : control h a f z w 0 C B)
    (i : 0 ≤ δ) (k : δ ≤ 1) (j : 0 ≤ C) (b : 0 ≤ B) :
    ‖trace (f * NormedSpace.exp (h+a)) - z*Complex.exp w‖ ≤ (ε+C*B*δ)*exp B := by
  refine le_of_tendsto_of_tendsto (diff_limit h a f z w).norm
    ((real_limit B).const_mul _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have q : 0 < Product.step n := by unfold Product.step; positivity
  simpa only [sub_zero,max_eq_left i] using early l d q k j b (fits.empty n hn)

end Mesh
end HH

module

public import Holstein.WaveDefect

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j o : List E} {A B : E → ℝ≥0∞}

theorem Stiff.defect_bound (p : Stiff (space l) k U) (h : Twin U U) (b : basis l)
    (v : E) (g : ‖v‖^2 ≤ 2*k*s) (j : 0 ≤ s) (y : s ≤ 1) (c : Continuous U) :
    test l U (defect v) 0 ≤ ENNReal.ofReal (8*s)*flux (reduce l U) 0 := by
  have a := (p.law le_rfl b).1
  have t := over_mono l (defect_pair v U) 0
  have z : Continuous (tilt v U) := c.sub (by fun_prop)
  rw [over_add _ (flux_mul_cont (by norm_num : (4:ℝ≥0∞) ≠ ⊤) c),
      over_scale _ _ (by norm_num : (4:ℝ≥0∞) ≠ ⊤),
      over_scale _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤),over_add _ (flux_cont z),
      over_flux a,over_flux ((p.tilt_of v).law le_rfl b).1,
      over_flux ((p.tilt_of (-v)).law le_rfl b).1] at t
  have n : 4*flux (reduce l U) 0 ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  apply (ENNReal.add_le_add_iff_left n).mp
  refine t.trans ?_
  have w := p.tilt_exp h b v g
  have w' := p.tilt_exp h b (-v) (by rw [norm_neg];exact g)
  have e : exp s ≤ 1+2*s := by
    have q := Real.abs_exp_sub_one_le (x:=s) (by rwa [abs_of_nonneg j])
    rw [abs_of_nonneg j] at q
    linarith only [(abs_le.mp q).2]
  have r : 2*(exp (-reduce l (tilt v U) 0)+exp (-reduce l (tilt (-v) U) 0)) ≤
      (4+8*s)*exp (-reduce l U 0) := by
    linarith only [w,w',mul_le_mul_of_nonneg_right e (exp_pos (-reduce l U 0)).le]
  rw [← add_mul]
  have u := ENNReal.ofReal_le_ofReal r
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,
    ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 4+8*s),
    ENNReal.ofReal_add (by norm_num) (by positivity : (0:ℝ) ≤ 8*s)] at u
  norm_num only [ENNReal.ofReal_ofNat] at u
  exact u

end Wave
end HH

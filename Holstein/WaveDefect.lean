module

public import Holstein.WaveCos
public import Holstein.WaveMoment
public import Holstein.WaveCompare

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

def defect (v x : E) := ENNReal.ofReal (1-cos (inner ℝ v x))

omit [FiniteDimensional ℝ E] in
theorem defect_cont (v : E) : Continuous (defect v) :=
  ENNReal.continuous_ofReal.comp (by fun_prop)

omit [FiniteDimensional ℝ E] in
theorem defect_fin (v x : E) : defect v x ≠ ⊤ := ENNReal.ofReal_ne_top

omit [FiniteDimensional ℝ E] in
theorem defect_le (v x : E) : defect v x ≤ 2 := by
  have u := ENNReal.ofReal_le_ofReal (show 1-cos (inner ℝ v x) ≤ 2 by
    linarith only [neg_one_le_cos (inner ℝ v x)])
  simpa only [defect,ENNReal.ofReal_ofNat] using u

omit [FiniteDimensional ℝ E] in
theorem defect_pair (v : E) (U : E → ℝ) (x : E) :
    4*flux U x+defect v x*flux U x ≤
      2*(flux (tilt v U) x + flux (tilt (-v) U) x) := by
  have p : (4+(1-cos (inner ℝ v x)))*exp (-U x) ≤
      2*(exp (-tilt v U x) + exp (-tilt (-v) U x)) := by
    rw [add_comm 4]
    refine (mul_le_mul_of_nonneg_right (defect_exp _) (exp_pos _).le).trans_eq ?_
    rw [mul_assoc,add_mul,← exp_add,← exp_add,tilt,tilt,inner_neg_left]
    ring_nf
  rw [← add_mul]
  have r := ENNReal.ofReal_le_ofReal p
  rw [ENNReal.ofReal_mul (by linarith only [cos_le_one (inner ℝ v x)] :
      0 ≤ 4+(1-cos (inner ℝ v x))),
    ENNReal.ofReal_add (by norm_num) (sub_nonneg.mpr (cos_le_one _)),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le] at r
  norm_num only [ENNReal.ofReal_ofNat] at r
  exact r

end Wave
end HH

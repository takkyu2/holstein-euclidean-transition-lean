module

public import Holstein.WaveMoment

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j o : List E} {A B : E → ℝ≥0∞}

def gauge (k : ℝ) (P : E → ℝ) (v : E) := √(k*‖v‖^2+P v)

def Both (k : ℝ) (P U : E → ℝ) :=
  ∀ v x, |chord U x v| ≤ k*‖v‖^2+P v

theorem Penalty.neg (q : Penalty I P) (v : E) : P (-v) = P v := by
  simpa using q.scales (-1) v

theorem Penalty.gauge_sq (q : Penalty I P) (u : 0 ≤ k) (v : E) :
    gauge k P v ^ 2 = k*‖v‖^2+P v :=
  Real.sq_sqrt (add_nonneg (mul_nonneg u (sq_nonneg _)) (q.nn _))

theorem Penalty.gauge_smul (q : Penalty I P) (k s : ℝ) (v : E) :
    gauge k P (s • v) = |s| *gauge k P v := by
  rw [gauge,gauge,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,q.scales,
    show k*(s^2*‖v‖^2)+s^2*P v = s^2*(k*‖v‖^2+P v) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem Penalty.parallelogram (q : Penalty I P) (h : v ∈ I ∨ w ∈ I) :
    P (v+w)+P (v-w) = 2*(P v+P w) := by
  rcases h with e|e
  · rw [add_comm v w,sub_eq_add_neg,add_comm v (-w),q.same _ _ e,q.same _ _ e,q.neg,q.off e]
    ring
  rw [sub_eq_add_neg,q.same _ _ e,q.same _ _ (I.neg_mem e),q.off e]
  ring

end Wave
end HH

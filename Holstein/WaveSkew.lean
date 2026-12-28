module

public import Holstein.WaveCaliper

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

theorem Penalty.cross (q : Penalty I P) (u : 0 ≤ k) (p : Both k P U)
    (h : v ∈ I) (x w : E) :
    |rect U x v w| ≤ 5*gauge k P v*gauge k P w :=
  (q.caliper_rule u p).price (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    ⟨x,v,w,Or.inl h,rfl,rfl,rfl⟩

theorem Penalty.skew (q : Penalty I P) (u : 0 ≤ k) (p : Both k P U)
    (e : Twin U U) (h : v ∈ I) (w : E) :
    ((U (v+w)-U (v-w))/2)^2 ≤ 25*(k*‖v‖^2)*(k*‖w‖^2+P w) := by
  have a : rect U (-w) v ((2:ℝ) • w) = U (v+w)-U (v-w) := by
    rw [rect,two_smul ℝ,show -w+v+(w+w) = v+w by abel,neg_add_cancel_left,e w,
      add_comm (-w) v,← sub_eq_add_neg];ring
  have t := q.cross u p h (-w) ((2:ℝ) • w)
  rw [a,q.gauge_smul,abs_of_pos (by norm_num : (0:ℝ)<2)] at t
  have r := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs,mul_pow,mul_pow,mul_pow,q.gauge_sq u,q.gauge_sq u,q.off h] at r
  linarith only [r]

end Wave
end HH

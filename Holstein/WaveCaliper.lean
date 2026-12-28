module

public import Holstein.WaveGauge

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

def caliper (I : Submodule ℝ E) (P U : E → ℝ) (k s t r : ℝ) :=
  ∃ x v w, (v ∈ I ∨ w ∈ I) ∧ s = gauge k P v ∧ t = gauge k P w ∧ r = |rect U x v w|

theorem Penalty.square (q : Penalty I P) (u : 0 ≤ k) (p : Both k P U)
    (h : v ∈ I ∨ w ∈ I) (x : E) :
    |rect U x v w| ≤ (gauge k P v + gauge k P w)^2 := by
  rw [four]
  have a (y z : E) : |chord U y (half z)| ≤ (k*‖z‖^2 + P z)/4 := by
    refine (p _ _).trans_eq ?_
    rw [half,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),q.scales]
    ring
  refine (abs_sub ..).trans ((add_le_add (a _ _) (a _ _)).trans ?_)
  rw [norm_add_sq_real,norm_sub_sq_real,add_sq (gauge ..),q.gauge_sq u,q.gauge_sq u]
  have f : 0 ≤ gauge k P v*gauge k P w := by unfold gauge;positivity
  linarith only [q.parallelogram h,q.nn v,q.nn w,mul_nonneg u (sq_nonneg ‖v‖),
    mul_nonneg u (sq_nonneg ‖w‖),f]

theorem Penalty.caliper_rule (q : Penalty I P) (u : 0 ≤ k) (p : Both k P U) :
    Balance (caliper I P U k) := by
  constructor
  · rintro _ _ _ ⟨x,v,w,h,rfl,rfl,rfl⟩
    exact ⟨x,w,v,h.symm,rfl,rfl,by rw [rect_sym]⟩
  · rintro _ _ _ ⟨x,v,w,h,rfl,rfl,rfl⟩
    have e : gauge k P v / 2 = gauge k P (half v) := by
      rw [half,q.gauge_smul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      ring
    have j : half v ∈ I ∨ w ∈ I := h.imp_left (I.smul_mem _)
    refine ⟨_,_,⟨x,half v,w,j,e,rfl,rfl⟩,⟨x+half v,half v,w,j,e,rfl,rfl⟩,?_⟩
    have t := rect_split U x (half v) (half v) w
    rw [twice] at t
    rw [t];apply abs_add_le
  rintro _ _ _ ⟨x,v,w,h,rfl,rfl,rfl⟩
  exact q.square u p h x

end Wave
end HH

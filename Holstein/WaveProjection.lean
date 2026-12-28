module

public import Holstein.WaveFamily

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}

theorem inside (I : Submodule ℝ E) (x : E) : I.starProjection x ∈ I :=
  (I.orthogonalProjectionOnto x).property

theorem shrink_cut (I : Submodule ℝ E) (x : E) : ‖cut I x‖ ≤ ‖x‖ := by
  simpa using cut_min I x I.zero_mem

theorem cut_zero (p : v ∈ I) : cut I v = 0 :=
  sub_eq_zero.mpr (Submodule.starProjection_eq_self_iff.mpr p).symm

theorem cut_add (I : Submodule ℝ E) (x v : E) :
    cut I (x+v) = cut I x + cut I v := by simp only [cut,map_add];abel

theorem cut_sub (I : Submodule ℝ E) (x v : E) :
    cut I (x-v) = cut I x - cut I v := by simp only [cut,map_sub];abel

theorem pythagoras (I : Submodule ℝ E) (v : E) :
    ‖v‖^2 = ‖cut I v‖^2 + ‖I.starProjection v‖^2 := by
  have y := (I.mem_orthogonal' _).mp (cut_orth I v) _ (inside I v)
  rw [← add_zero (‖cut I v‖^2),← mul_zero (2:ℝ),← y,← norm_add_sq_real,
    cut,sub_add_cancel]

theorem shrink_proj (I : Submodule ℝ E) (v : E) : ‖I.starProjection v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [pythagoras I v]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem cut_slice (I : Submodule ℝ E) (v : E) : cut I v + I.starProjection v = v :=
  sub_add_cancel _ _

theorem cut_eq (t : v ∈ Iᗮ) : cut I v = v := by
  have g := (I.mem_orthogonal _).mp (cut_orth I v) _ (inside I v)
  rw [cut,inner_sub_right,(I.mem_orthogonal _).mp t _ (inside I v),
    real_inner_self_eq_norm_sq] at g
  have h : ‖I.starProjection v‖ = 0 := by nlinarith
  rw [cut,norm_eq_zero.mp h,sub_zero]

end Wave
end HH

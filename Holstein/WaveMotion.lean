module

public import Holstein.WaveDriftBound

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

omit [FiniteDimensional ℝ E] in
theorem Profile.displace (p : Profile I k m P U) (v w : E) :
    Profile I k m P (drift k v w U) := by
  refine ⟨p.valid,p.strong,p.err,drift_lines p.lines _ _ _,?_,?_⟩
  · intro d x;rw [drift_chord];apply p.lo
  intro d x;rw [drift_chord];apply p.hi

theorem Profile.motion (p : Profile I k m P U) (g : space l ≤ I) (b : basis l)
    (v w : E) : allowed l (drift k v w U) :=
  (((p.displace v w).rigid g).law le_rfl b).1

omit [FiniteDimensional ℝ E] in
theorem drift_diff (k : ℝ) (U : E → ℝ) (x v w d : E) :
    drift k 0 (w+d) U (x+v)+drift k 0 (w-d) U (x-v)-2*drift k 0 w U x =
      chord U x v - 2*k*inner ℝ v d + k*‖d‖^2 := by
  simp only [chord,drift,base,add_zero,norm_add_sq_real,norm_sub_sq_real,inner_add_left,
    inner_add_right,inner_sub_left,inner_sub_right]
  rw [real_inner_comm d v]
  ring

omit [FiniteDimensional ℝ E] in
theorem move_low (k : ℝ) (h : 0 ≤ k) (v d : E) :
    -k*‖d‖^2 ≤ (k-k/16)*‖v‖^2 - 2*k*inner ℝ v d + k*‖d‖^2 := by
  have t := (le_abs_self _).trans (abs_real_inner_le_norm v d)
  linarith only [mul_le_mul_of_nonneg_left t h,mul_nonneg h (sq_nonneg (‖v‖-2*‖d‖)),
    mul_nonneg h (sq_nonneg ‖v‖)]

omit [FiniteDimensional ℝ E] in
theorem move_high (k : ℝ) (h : 0 ≤ k) (v d : E) :
    (k+k/16)*‖v‖^2 - 2*k*inner ℝ v d + k*‖d‖^2 ≤ 3*k*(‖v‖^2+‖d‖^2) := by
  have t := (neg_le_abs _).trans (abs_real_inner_le_norm v d)
  linarith only [mul_le_mul_of_nonneg_left t h,mul_nonneg h (sq_nonneg (‖v‖-‖d‖)),
    mul_nonneg h (sq_nonneg ‖v‖),mul_nonneg h (sq_nonneg ‖d‖)]

end Wave
end HH

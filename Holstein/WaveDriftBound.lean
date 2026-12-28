module

public import Holstein.WaveDrift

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
theorem drift_lip (p : narrow I (2*k) U) (u : 0 < k) (a : v ∈ I) (w : E) :
    Lip I U (drift k v w U) (6*k*(‖v‖+‖w‖)) := by
  intro x d h
  rw [drift_increment,rect_sym]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_pos u]
  have e := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w d) u.le
  linarith only [p.rect_le (by positivity) a h x,e,show 0 ≤ k*‖w‖*‖d‖ by positivity]

omit [FiniteDimensional ℝ E] in
theorem Profile.drift_of (p : Profile I k m P U) (a : v ∈ I) (w : E) :
    Lip I U (drift k v w U) (6*k*(‖v‖+‖w‖)) := by
  have h : narrow I (2*k) U := by
    intro d j x
    have t := abs_le.mp (p.round_of d j x)
    rw [abs_le]
    have w := mul_le_mul_of_nonneg_right (show m ≤ k by linarith only [p.strong]) (sq_nonneg ‖d‖)
    constructor <;> linarith only [t.1,t.2,w,mul_nonneg p.err (sq_nonneg ‖d‖)]
  exact drift_lip h (by linarith only [p.strong,p.err]) a w

omit [FiniteDimensional ℝ E] in
theorem Lip.drift_of (p : Lip I (base k) U R) (u : 0 ≤ k) (v w : E) :
    Lip I (base k) (drift k v w U) (R+k*(‖v‖+‖w‖)) := by
  intro x d h
  have a : drift k v w U (x+d) - base k (x+d) - (drift k v w U x-base k x) =
      U (x+v+d)-base k (x+v+d)-(U (x+v)-base k (x+v)) +
        k*(inner ℝ v d - inner ℝ w d) := by
    simp only [drift,base,norm_add_sq_real,inner_add_left,inner_add_right]
    rw [add_right_comm x d v]
    ring
  rw [a]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg u,add_mul,mul_assoc k,add_mul]
  exact add_le_add (p _ _ h) (mul_le_mul_of_nonneg_left ((abs_sub ..).trans
    (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))) u)

end Wave
end HH

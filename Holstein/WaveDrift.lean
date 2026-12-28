module

public import Holstein.WavePiece
public import Holstein.WaveAdd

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

def drift (k : ℝ) (v w : E) (U : E → ℝ) (x : E) :=
  U (x+v) - k * inner ℝ w (x+v) + base k w

omit [FiniteDimensional ℝ E] in
theorem drift_chord (k : ℝ) (v w : E) (U : E → ℝ) (x d : E) :
    chord (drift k v w U) x d = chord U (x+v) d := by
  rw [← shift_chord]
  simp only [chord,shift,drift,inner_add_right,inner_sub_right];ring

omit [FiniteDimensional ℝ E] in
theorem drift_lines (p : Lines U) (k : ℝ) (v w : E) : Lines (drift k v w U) := by
  intro x d
  have h : Continuous (line (shift v U) x d) := by rw [shift_line];apply p
  exact (h.sub (show Continuous (fun s : ℝ => k*inner ℝ w (x+s • d+v)) by fun_prop)).add
    continuous_const

omit [FiniteDimensional ℝ E] in
theorem drift_rect (k : ℝ) (v w : E) (U : E → ℝ) (x a b : E) :
    rect (drift k v w U) x a b = rect U (x+v) a b := by
  simp only [rect,drift,inner_add_right]
  rw [add_right_comm (x+a) b v,add_right_comm x a v,add_right_comm x b v]
  ring

omit [FiniteDimensional ℝ E] in
theorem drift_increment (k : ℝ) (v w : E) (U : E → ℝ) (x d : E) :
    drift k v w U (x+d)-U (x+d)-(drift k v w U x-U x) =
      rect U x d v - k*inner ℝ w d := by
  simp only [rect,drift,inner_add_right];ring

omit [FiniteDimensional ℝ E] in
theorem drift_zero (k : ℝ) (U : E → ℝ) : drift k 0 0 U = U := by
  ext x;simp [drift,base]

end Wave
end HH

module

public import Holstein.WaveBoxBound
public import Holstein.WaveTranslate
public import Holstein.WaveMixed

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}

def flaw (k : ℝ) (U : E → ℝ) (x : E) := U x - k/2 * ‖x‖^2

def round (I : Submodule ℝ E) (k s : ℝ) (U : E → ℝ) :=
  ∀ v ∈ I, ∀ x, |chord U x v-k*‖v‖^2| ≤ s*‖v‖^2

theorem round.narrow_of (h : round I k s U) : narrow I s (flaw k U) := by
  intro v e x
  have z : chord (flaw k U) x v = chord U x v-k*‖v‖^2 := by
    simp only [chord,flaw,norm_add_sq_real,norm_sub_sq_real]
    ring
  rw [z]
  exact h v e x

theorem horizontal (h : round I k s U) (y : 0 < s) (p : v ∈ I) (g : J ≤ I)
    (z : v ∈ Jᗮ) : Lip J U (shift v U) (3*s*‖v‖) := by
  intro x u a
  have r : rect (flaw k U) x v u = shift v U (x+u) - U (x+u) - (shift v U x-U x) := by
    rw [rect,shift,shift,add_right_comm x v]
    have j := (J.mem_orthogonal _).mp z u a
    simp only [flaw,norm_add_sq_real,inner_add_left,j]
    ring
  rw [← r]
  exact h.narrow_of.rect_le y p (g a) x

theorem Lip.direct (p : Lip I U V s) (v : E) (r : v ∈ I) (x : E) :
    |U x + shift v V x - (V x + shift v U x)| ≤ s*‖v‖ := by
  rw [shift,shift,show U x+V (x+v)-(V x+U (x+v))=V (x+v)-U (x+v)-(V x-U x) by ring]
  exact p x v r

end Wave
end HH

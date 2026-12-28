module

public import Holstein.WaveParity
public import Holstein.WaveWeight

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

def tilt (v : E) (U : E → ℝ) (x : E) := U x - inner ℝ v x

omit [FiniteDimensional ℝ E] in
theorem tilt_chord (v : E) (U : E → ℝ) (x d : E) :
    chord (tilt v U) x d = chord U x d := by
  simp only [chord,tilt,inner_add_right,inner_sub_right];ring

omit [FiniteDimensional ℝ E] in
theorem Stiff.tilt_of (p : Stiff I k U) (v : E) : Stiff I k (tilt v U) := by
  refine ⟨?_,p.pos,?_,fun w => ?_⟩
  · intro x d
    exact (p.regular x d).sub (by fun_prop :
      Continuous (fun s : ℝ => inner ℝ v (x+s • d)))
  · intro d g x
    rw [tilt_chord];apply p.bond _ g
  obtain ⟨D,r⟩ := p.margin w
  exact ⟨D,fun s e z h x => by rw [tilt_chord];apply r s e _ h⟩

omit [FiniteDimensional ℝ E] in
theorem Twin.tilt_of (t : Twin U U) (v : E) : Twin (tilt (-v) U) (tilt v U) := by
  intro x
  rw [tilt,tilt,t x,inner_neg_left,inner_neg_right,neg_neg]

omit [FiniteDimensional ℝ E] in
theorem tilt_cost (u : 0 < k) (v w : E) :
    -(‖v‖^2 / k) ≤ k*‖w‖^2-2*inner ℝ v w := by
  have b := (le_abs_self _).trans (abs_real_inner_le_norm v w)
  rw [neg_le,le_div_iff₀ u]
  nlinarith only [sq_nonneg (k*‖w‖-‖v‖),mul_le_mul_of_nonneg_right b u.le]

end Wave
end HH

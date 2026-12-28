module

public import Holstein.WaveAdd

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : E → ℝ}
    {A B : E → ℝ≥0∞} {l j o : List E}

theorem across (A : E → ℝ≥0∞) {w : E} (h : w ∈ space l) (x : E) :
    over l A (x+w) = over l A x := by
  induction l generalizing w x with
  | nil =>
    rw [space,Submodule.mem_bot] at h
    rw [h,add_zero]
  | cons d l ih =>
    obtain ⟨s,v,g,rfl⟩ := space_iff.mp h
    have e (t : ℝ) :
        over l A (x+(s • d+v)+t • d) = over l A (x+(s+t) • d) := by
      rw [← add_assoc,add_right_comm _ v,ih g,add_smul,← add_assoc]
    simp only [over]
    simp_rw [e]
    exact lintegral_add_left_eq_self (fun t : ℝ => over l A (x+t • d)) s

theorem replace_axis {d w : E} (A : E → ℝ≥0∞) (h : d+w ∈ space l) :
    over (d::l) A = over (w::l) A := by
  funext x
  have t (s : ℝ) : over l A (x+s • d) = over l A (x+(-s) • w) := by
    have k : x+(-s) • w + s • (d+w) = x+s • d := by rw [smul_add,neg_smul];abel
    exact (congrArg (over l A) k.symm).trans (across _ ((space l).smul_mem s h) _)
  simp only [over]
  simp_rw [t]
  exact lintegral_neg_eq_self (fun s : ℝ => over l A (x+s • w))

end Wave
end HH

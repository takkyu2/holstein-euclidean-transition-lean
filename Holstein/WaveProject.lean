module

public import Holstein.WaveSlice

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {U V : E → ℝ} {d v w x : E} {a b : ℝ}

theorem step (U : E → ℝ) (x d v : E) (s t : ℝ) :
    chord U (x+((s+t)/2) • d) (v+((s-t)/2) • d) =
      line U (x+v) d s + line U (x-v) d t - 2 * line U x d ((s+t)/2) := by
  have e : x+((s+t)/2) • d+(v+((s-t)/2) • d) = x+v+s • d := by
    rw [add_add_add_comm,← add_smul,show (s+t)/2+(s-t)/2=s by ring]
  have j : x+((s+t)/2) • d-(v+((s-t)/2) • d) = x-v+t • d := by
    rw [add_sub_add_comm,← sub_smul,show (s+t)/2-(s-t)/2=t by ring]
  rw [chord,e,j];rfl

theorem down (g : Good d U) (p : ∀ t : ℝ, lower U (v+t • d) a) :
    lower (Sweep d U) v a := by
  intro x
  apply below (g _) (g _) (g _)
  intro s t
  rw [← step]
  apply p

theorem up (g : Good d U) (p : upper U v a) :
    upper (Sweep d U) v a := by
  intro x
  apply above (g _) (g _) (g _)
  intro s
  have y := step U x d v s s
  rw [show (s+s)/2 = s by ring,sub_self,zero_div,zero_smul,add_zero] at y
  rw [← y]
  apply p

theorem up_shift (g : Good d U) (t : ℝ) (p : upper U (v+t • d) a) :
    upper (Sweep d U) v a := by
  intro x
  have q := up g p x
  rw [chord,← add_assoc,slide,← sub_sub,sub_eq_add_neg (x-v),← neg_smul,slide] at q
  exact q

end Wave
end HH

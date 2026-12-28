module

public import Holstein.WaveProject

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {U V : E → ℝ} {d v w x : E} {a b : ℝ}

def Room (U : E → ℝ) (d : E) :=
  ∀ v, ∃ C : ℝ, ∀ l : ℝ, |l| ≤ 1 → ∀ t : ℝ, lower U (l • v+t • d) (-C)

theorem smooth (c : Lines U) (h : Firm U d a) (y : 0 < a) (b : Room U d) :
    Lines (Sweep d U) := by
  intro x v
  refine free_cont (fun s => line U (x+s • v) d) (fun _ => c _ _) ?_ y (fun _ => h.bowl _) ?_
  · intro t
    have e (s : ℝ) : line U (x+s • v) d t = line U (x+t • d) v s := by
      simp only [line,add_right_comm x (s • v)]
    simp_rw [e]
    exact c _ _
  intro s
  obtain ⟨C,j⟩ := b v
  refine ⟨C,fun l p t => ?_⟩
  rw [add_smul,← add_assoc x,sub_smul,← add_sub_assoc x]
  have z := step U (x+s • v) d (l • v) t 0
  rw [sub_zero,add_zero] at z
  rw [← z]
  apply j _ p

theorem room (p : ∀ v, lower U v 0) (d : E) : Room U d := by
  intro v
  exact ⟨0,fun _ _ _ => by rw [neg_zero]; apply p⟩

theorem down_zero (p : ∀ v, lower U v 0) (g : Good d U) (v : E) :
    lower (Sweep d U) v 0 := down g fun _ => p _

end Wave
end HH

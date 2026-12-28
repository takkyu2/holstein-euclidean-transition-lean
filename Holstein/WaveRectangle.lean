module

public import Holstein.WaveBalance
public import Holstein.WaveStiff

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {U V : E → ℝ} {d v w x : E} {a b : ℝ}
variable {W : E → ℝ} {l : List E}

def rect (U : E → ℝ) (x v w : E) :=
  U (x+v+w) - U (x+v) - (U (x+w)-U x)

omit [Module ℝ E] in
theorem rect_sym (U : E → ℝ) (x v w) : rect U x v w = rect U x w v := by
  rw [rect,rect,add_right_comm];ring

omit [Module ℝ E] in
theorem rect_split (U : E → ℝ) (x u v w) :
    rect U x (u+v) w = rect U x u w + rect U (x+u) v w := by
  simp only [rect,add_assoc];ring

def half (v : E) := (1/2:ℝ) • v
theorem twice (v : E) : half v + half v = v := by
  rw [half,← add_smul,show (1:ℝ)/2+1/2=1 by norm_num,one_smul]

theorem four (U : E → ℝ) (x v w) :
    rect U x v w = chord U (x+half (v+w)) (half (v+w)) -
      chord U (x+half (v+w)) (half (v-w)) := by
  have r : half (v+w) + half (v-w) = v := by
    rw [half,half,← smul_add,add_add_sub_cancel,smul_add]
    exact twice _
  have t : half (v+w) - half (v-w) = w := by
    rw [half,half,← smul_sub,show v+w-(v-w) = w+w by abel,smul_add]
    exact twice _
  rw [rect,chord,chord,add_assoc x (half _),twice,add_sub_cancel_right,
    add_assoc x (half _),r,add_sub_assoc x,t,add_assoc]
  ring

end Wave
end HH

module

public import Holstein.WaveSumLow
public import Holstein.WaveSumHigh

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → E → ℝ}

theorem gather (p : ∀ i, allowed l (F i)) : reduce l (unite F) = unite (fun i => reduce l (F i)) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp only [allowed] at p
    funext x
    simp only [reduce,ih (fun i => (p i).2)]
    rw [Sweep,free,mass_after (fun i => (p i).1)];rfl

omit [Fintype ι] [Nonempty ι] in
theorem close_of_lip (h : ∀ i j, Lip I (F i) (F j) s) (p : v ∈ I) :
    Close F v (s*‖v‖) := fun i j x => h j i x v p

theorem merge_round (h : ∀ i, round I k m (F i)) (c : ∀ i j, Lip I (F i) (F j) s) :
    round I k (m+s^2) (unite F) := by
  intro v p x
  have a (i) : lower (F i) v ((k-m)*‖v‖^2) := by
    intro y
    linarith only [(abs_le.mp (h i v p y)).1]
  have b (i) : upper (F i) v ((k+m)*‖v‖^2) := by
    intro y
    linarith only [(abs_le.mp (h i v p y)).2]
  rw [abs_le]
  constructor
  · linarith only [merge_lower a (close_of_lip c p) x]
  linarith only [merge_upper b x,show 0 ≤ s^2*‖v‖^2 by positivity]

end Wave
end HH

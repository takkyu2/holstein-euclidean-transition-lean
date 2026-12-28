module

public import Holstein.WavePenalty

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → E → ℝ}

theorem reunite (p : ∀ i, Profile I k m P (F i)) (y : ∀ i, Elastic (F i) k R)
    (g : J ≤ I) (f : ∀ i j, Lip J (F i) (F j) s)
    (u : 0 ≤ s) (z : m+2*s^2 < k) :
    Profile J k (m+2*s^2) (fun v => P v + 8*R^2*‖cut J v‖^2) (unite F) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨(p i).valid.add (cut_off J _ (by positivity)) g,sub_pos.mpr z,
    add_nonneg (p i).err (by positivity),sum_lines (fun a => (p a).lines),?_,?_⟩
  · intro v x
    refine le_trans ?_ (merge_lower (fun a => (p a).lo v) (close_cut f u y v) x)
    linarith only [sq_nonneg (s*‖v‖-2*R*‖cut J v‖)]
  intro v x
  refine (merge_upper (fun a => (p a).hi v) x).trans ?_
  linarith only [show 0 ≤ s^2*‖v‖^2 by positivity]

omit [FiniteDimensional ℝ E] in
theorem closure (p : ∀ i, Profile I k m P (F i)) (f : ∀ i j, Lip ⊤ (F i) (F j) s)
    (z : m+s^2 < k) :
    Profile I k (m+s^2) P (unite F) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨(p i).valid,sub_pos.mpr z,add_nonneg (p i).err (sq_nonneg _),
    sum_lines (fun a => (p a).lines),?_,?_⟩
  · intro v x
    refine le_trans ?_ (merge_lower (fun a => (p a).lo v)
      (close_of_lip f (show v ∈ (⊤ : Submodule ℝ E) from Submodule.mem_top)) x)
    linarith
  intro v x
  refine (merge_upper (fun a => (p a).hi v) x).trans ?_
  linarith only [show 0 ≤ s^2*‖v‖^2 by positivity]

end Wave
end HH

module

public import Holstein.CoveRoll

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Cove

open scoped ENNReal
open Sea
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {A B : E → ℝ≥0∞} {x v : E} {l : List E}

omit [MeasurableSpace E] [BorelSpace E] in
theorem invariant (l : List E) (i : ∀ y, A (y+v) = A y) (x : E) :
    circle l A (x+v) = circle l A x := by rw [circle_shift,show (fun y => A (y+v)) = A from funext i]

theorem slide (a : Measurable A) (e : ∀ u ∈ l, ∀ x n, A (x+Arc.step n • u) = A x)
    (h : v ∈ Wave.space l) (x : E) : circle l A (x+v) = circle l A x := by
  induction l generalizing x v with
  | nil =>
    rw [Wave.space,Submodule.mem_bot] at h
    rw [h,add_zero]
  | cons u l ih =>
    obtain ⟨t,z,w,rfl⟩ := Wave.space_iff.mp h
    have b (y : E) (n : ℤ) : circle l A (y+Arc.step n • u) = circle l A y :=
      invariant _ (fun y => e _ List.mem_cons_self y n) _
    have r := roll_one (fun s : ℝ => circle l A (x+s • u)) ((circle_meas _ a).comp
      (show Continuous (fun s : ℝ => x+s • u) by fun_prop).measurable)
      (fun s n => by rw [add_smul,← add_assoc,b]) t
    simp only [circle]
    rw [← r]
    refine lintegral_congr fun s => ?_
    rw [← add_assoc,add_right_comm (x+t • u) z,ih (fun d y => e d (List.mem_cons_of_mem u y)) w,
      add_smul,add_assoc,add_comm (t • u)]

end Cove
end HH

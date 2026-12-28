module

public import Holstein.WaveFill

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}

omit [FiniteDimensional ℝ E] in
theorem increment (p : allowed l U) (e : ∀ z ∈ space l, U (x+z+v)-U (x+z) ≤ a) :
    reduce l U (x+v) - reduce l U x ≤ a := by
  induction l generalizing x with
  | nil =>
    have y := e 0 (space []).zero_mem
    simpa [reduce] using y
  | cons d l ih =>
    rw [allowed] at p
    have j (t : ℝ) :
        line (reduce l U) (x+v) d t + line (reduce l U) (x+v) d t -
          2*line (reduce l U) x d t ≤ 2*a := by
      have u : reduce l U (x+t • d+v) - reduce l U (x+t • d) ≤ a := by
        refine ih p.2 (fun z h => ?_)
        rw [add_assoc x]
        exact e _ (space_iff.mpr ⟨t,z,h,rfl⟩)
      rw [line,line,add_right_comm x v];linarith
    have w := above (p.1 (x+v)) (p.1 (x+v)) (p.1 x) j
    simp only [reduce,Sweep]
    linarith only [w]

omit [FiniteDimensional ℝ E] in
theorem oscillation (p : allowed l U)
    (e : ∀ z ∈ space l, |U (x+z+v)-U (x+z)-a| ≤ b) :
    |reduce l U (x+v)-reduce l U x-a| ≤ b := by
  have i : reduce l U (x+v)-reduce l U x ≤ b+a :=
    increment p fun z u => by linarith only [(abs_le.mp (e z u)).2]
  have j : reduce l U (x+v+ -v)-reduce l U (x+v) ≤ b-a := by
    refine increment p fun z u => ?_
    rw [add_right_comm x v,add_neg_cancel_right]
    linarith only [(abs_le.mp (e z u)).1]
  rw [add_neg_cancel_right] at j
  exact abs_le.mpr ⟨by linarith only [j],by linarith only [i]⟩

end Wave
end HH

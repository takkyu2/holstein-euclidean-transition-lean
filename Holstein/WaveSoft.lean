module

public import Holstein.WaveIncrement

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

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
theorem unite_order {x y : E} (e : ∀ i, F i y - F i x ≤ a) :
    unite F y - unite F x ≤ a := by
  have t : total F x ≤ exp a * total F y := by
    rw [total,total,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← exp_add,exp_le_exp];linarith only [e i]
  rw [← undo,← undo,← exp_add,exp_le_exp] at t
  linarith only [t]

omit [FiniteDimensional ℝ E] in
theorem soft (p : ∀ i, Lip I U (F i) s) : Lip I U (unite F) s := by
  intro x u h
  have j : unite F (x+u) - unite F x ≤ s*‖u‖+U (x+u)-U x :=
    unite_order fun i => by linarith only [(abs_le.mp (p i x u h)).2]
  have k : unite F x - unite F (x+u) ≤ s*‖u‖-U (x+u)+U x :=
    unite_order fun i => by linarith only [(abs_le.mp (p i x u h)).1]
  rw [abs_le];constructor <;> linarith only [j,k]

omit [FiniteDimensional ℝ E] in
theorem Elastic.soft_of (p : ∀ i, Elastic (F i) k R) : Elastic (unite F) k R :=
  soft p

theorem cut_off (I : Submodule ℝ E) (R : ℝ) (h : 0 ≤ R) :
    Penalty I (fun x => R*‖cut I x‖^2) where
  nn _ := by positivity
  scales s x := by rw [cut_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs];ring
  same _ _ h := by rw [cut_add,cut_zero h,add_zero]

end Wave
end HH

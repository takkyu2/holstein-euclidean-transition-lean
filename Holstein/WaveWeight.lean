module

public import Holstein.WaveDrift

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

def adjust (k : ℝ) (v w : E) (A : E → ℝ≥0∞) (x : E) :=
  A (x-v) * ENNReal.ofReal (exp (k * inner ℝ w x - base k w))

omit [FiniteDimensional ℝ E] in
theorem adjust_cont (p : Continuous A) (k : ℝ) (v w : E) : Continuous (adjust k v w A) := by
  have a := p.comp (continuous_id.sub (continuous_const (y:=v)))
  have b : Continuous (fun x => ENNReal.ofReal (exp (k * inner ℝ w x - base k w))) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  exact a.ennreal_mul b (fun _ => Or.inr ENNReal.ofReal_ne_top)
    (fun _ => Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (exp_pos _)))

omit [FiniteDimensional ℝ E] in
theorem adjust_finite (p : ∀ x, A x ≠ ⊤) (k : ℝ) (v w x : E) :
    adjust k v w A x ≠ ⊤ :=
  ENNReal.mul_ne_top (p _) ENNReal.ofReal_ne_top

omit [FiniteDimensional ℝ E] in
theorem adjust_blind (p : Blind I A) (k : ℝ) (v : E) (h : ∀ z ∈ I, inner ℝ w z = 0) :
    Blind I (adjust k v w A) := by
  intro x z j
  rw [adjust,adjust,add_sub_right_comm,p _ _ j,inner_add_right,h z j,add_zero]

omit [FiniteDimensional ℝ E] in
theorem test_drift (l : List E) (k : ℝ) (v w : E) (U : E → ℝ) (A : E → ℝ≥0∞) (x : E) :
    test l (drift k v w U) A x = test l U (adjust k v w A) (x+v) := by
  refine over_orbit fun z _ => ?_
  simp only [adjust,drift,flux,add_right_comm x z v,add_sub_right_comm (x+v) z v,add_sub_cancel_right]
  rw [mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 3
  ring

end Wave
end HH
